import NES.Proof.Blind
import NES.Spec.Console

/-! # Whole frames of two runs that differ only in pad 1

A frame is a loop of instructions. Most instructions pass `Bus.chk`. The few that handle
the buttons do not, and are covered by a `Stretch`: a number of instructions, proved
separately, after which the two runs are related again. `chkRun` checks a frame of one
run this way, and `chkRun_sound` says what it means for every other run. -/

namespace NES

/-- A way to get past instructions that `Bus.chk` refuses. `app s T p0` looks at the run
being checked and answers with a number of instructions and the bytes that may differ
after them. The stretch must not contain the end of the frame, in either run. -/
structure Stretch (ok : UInt8 → Prop) (okRam : Nat → UInt8 → Prop) where
  app : Console → List Nat → UInt32 → Option (Nat × List Nat)
  sound : ∀ (s s' : Console) (T : List Nat) (p0 : UInt32) (n : Nat) (T' : List Nat),
    app s T p0 = some (n, T') → Blind ok okRam p0 T s s' →
    Blind ok okRam p0 T' (Cpu.execs n s).2 (Cpu.execs n s').2 ∧
    ∀ k, k < n → (Cpu.execs k s).2.hw.ppu.frameCount = s.hw.ppu.frameCount ∧
      (Cpu.execs k s').2.hw.ppu.frameCount = s.hw.ppu.frameCount

theorem Cpu.execs_succ (n : Nat) (s : Console) : (Cpu.execs (n + 1) s).2 = (Cpu.execs n (Cpu.exec s).2).2 := by
  simp only [Cpu.execs, CM.bind_apply]

theorem getPpu_lift (s : Console) : (liftM getPpu : CM Ppu) s = (s.hw.ppu, s) := by cases s; rfl

/-- The frame loop steps over instructions during which the frame does not end. -/
theorem Console.frameLoop_skip (frame : UInt32) (fuel : Nat) : ∀ (n : Nat) (s : Console),
    (∀ k, k < n → (Cpu.execs k s).2.hw.ppu.frameCount = frame) →
    Console.frameLoop frame (n + fuel) s = Console.frameLoop frame fuel (Cpu.execs n s).2
  | 0, s, _ => by rw [Nat.zero_add]; rfl
  | n + 1, s, h => by
    have h0 : s.hw.ppu.frameCount = frame := h 0 (Nat.succ_pos n)
    have ih := Console.frameLoop_skip frame fuel n (Cpu.exec s).2 (fun k hk => by
      rw [← Cpu.execs_succ]; exact h (k + 1) (Nat.succ_lt_succ hk))
    rw [Cpu.execs_succ, ← ih, Nat.add_right_comm]
    simp only [Console.frameLoop, CM.bind_apply, getPpu_lift, h0, beq_self_eq_true, ite_true]

variable {ok : UInt8 → Prop} {okRam : Nat → UInt8 → Prop}

/-- Check the frame loop: `gas` bounds the work, `fuel` is the loop's own. -/
def chkFrame (W : Stretch ok okRam) (p0 frame : UInt32) : Nat → Nat → Console → List Nat → Option (Console × List Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, s, T => some (s, T)
  | gas + 1, fuel + 1, s, T =>
    if s.hw.ppu.frameCount == frame then
      match W.app s T p0 with
      | some (n, T') =>
        if n ≤ fuel + 1 then chkFrame W p0 frame gas (fuel + 1 - n) (Cpu.execs n s).2 T' else none
      | none =>
        match Cpu.execB.chk s T with
        | some (_, s1, T1) => chkFrame W p0 frame gas fuel s1 T1
        | none => none
    else some (s, T)

theorem chkFrame_sound (W : Stretch ok okRam) (p0 frame : UInt32) :
    ∀ (gas fuel : Nat) (s s' : Console) (T : List Nat) (s1 : Console) (T1 : List Nat),
      chkFrame W p0 frame gas fuel s T = some (s1, T1) → Blind ok okRam p0 T s s' →
      (Console.frameLoop frame fuel s).2 = s1 ∧
      Blind ok okRam p0 T1 s1 (Console.frameLoop frame fuel s').2 := by
  intro gas
  induction gas with
  | zero => intro fuel s s' T s1 T1 h; cases h
  | succ gas ih =>
    intro fuel s s' T s1 T1 h hb
    cases fuel with
    | zero =>
      simp only [chkFrame, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hb⟩
    | succ fuel =>
      simp only [chkFrame] at h
      split at h
      · rename_i hf
        have hf : s.hw.ppu.frameCount = frame := by simpa using hf
        split at h
        · rename_i n T' happ
          split at h
          · rename_i hn
            obtain ⟨hb', hfc⟩ := W.sound s s' T p0 n T' happ hb
            obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ h hb'
            have hs : fuel + 1 = n + (fuel + 1 - n) := by omega
            rw [hs, Console.frameLoop_skip frame _ n s (fun k hk => ((hfc k hk).1).trans hf),
              Console.frameLoop_skip frame _ n s' (fun k hk => ((hfc k hk).2).trans hf)]
            exact ⟨e1, e2⟩
          · cases h
        · split at h
          · rename_i a s2 T2 hc
            obtain ⟨r1, s2', r2, hb'⟩ := Bus.chk_sound Cpu.execB s s' T a s2 T2 hc hb
            rw [Cpu.execB_run] at r1 r2
            obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ h hb'
            have hf' : s'.hw.ppu.frameCount = frame := by rw [hb.hw]; exact hf
            simp only [Console.frameLoop, CM.bind_apply, getPpu_lift, hf, hf', beq_self_eq_true, ite_true, r1, r2]
            exact ⟨e1, e2⟩
          · cases h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hf' : ¬ (s'.hw.ppu.frameCount == frame) = true := by rw [hb.hw]; exact hf
        simp only [Console.frameLoop, CM.bind_apply, getPpu_lift, hf, hf', ite_false, Bool.false_eq_true]
        exact ⟨rfl, hb⟩

/-- Check one frame of the run that holds `inp`. -/
def chkRun (W : Stretch ok okRam) (inp : Input) (s : Console) (T : List Nat) : Option (Console × List Nat) :=
  let s0 := (Console.setNext inp s).2
  match chkFrame W s.held.polls s0.hw.ppu.frameCount 40000 40000 s0 T with
  | some (s1, T1) => some ((liftHw Apu.endFrame s1).2, T1)
  | none => none

theorem Blind.setNext {p0 : UInt32} {T : List Nat} {s s' : Console} (hb : Blind ok okRam p0 T s s')
    (inp inp' : Input) (h1 : ok inp'.pad1) (h2 : inp'.pad2 = inp.pad2) (h3 : inp'.reset = inp.reset)
    (h4 : inp'.power = inp.power) :
    Blind ok okRam s.held.polls T (Console.setNext inp s).2 (Console.setNext inp' s').2 := by
  cases s; cases s'
  exact { hb with next2 := h2, nextReset := h3, nextPower := h4, okNext := h1, steady := fun h => absurd rfl h }

theorem Console.runFrame_eq_aux (inp : Input) (s : Console) (fuel : Nat) :
    ((do Console.setNext inp; Console.frameLoop (← getPpu).frameCount fuel; Apu.endFrame : CM Unit) s).2 =
      (liftHw Apu.endFrame
        (Console.frameLoop (Console.setNext inp s).2.hw.ppu.frameCount fuel (Console.setNext inp s).2).2).2 := by
  simp only [CM.bind_apply, getPpu_lift]
  rfl

theorem Console.runFrame_eq (inp : Input) (s : Console) :
    Console.runFrame inp s =
      (liftHw Apu.endFrame
        (Console.frameLoop (Console.setNext inp s).2.hw.ppu.frameCount 40000 (Console.setNext inp s).2).2).2 :=
  Console.runFrame_eq_aux inp s 40000

/-- If a frame of one run passes the check, then any run related to it, holding any
allowed buttons on pad 1 and the same otherwise, ends the frame related to it again. -/
theorem chkRun_sound (W : Stretch ok okRam) (inp inp' : Input) (s s' : Console) (T T1 : List Nat)
    (s1 : Console) (p0 : UInt32) (h : chkRun W inp s T = some (s1, T1)) (hb : Blind ok okRam p0 T s s')
    (h1 : ok inp'.pad1) (h2 : inp'.pad2 = inp.pad2) (h3 : inp'.reset = inp.reset)
    (h4 : inp'.power = inp.power) :
    Console.runFrame inp s = s1 ∧ Blind ok okRam s.held.polls T1 s1 (Console.runFrame inp' s') := by
  simp only [chkRun] at h
  split at h
  · rename_i s2 T2 hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb0 := hb.setNext inp inp' h1 h2 h3 h4
    obtain ⟨e1, e2⟩ := chkFrame_sound W _ _ _ _ _ _ _ _ _ hc hb0
    have ef : (Console.setNext inp' s').2.hw.ppu.frameCount = (Console.setNext inp s).2.hw.ppu.frameCount := by
      rw [hb0.hw]
    rw [Console.runFrame_eq, Console.runFrame_eq, ef, e1]
    exact ⟨rfl, (e2.liftHw Apu.endFrame).2⟩
  · cases h

end NES
