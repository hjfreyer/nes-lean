import NES.Proof.Bus

/-! # Runs that differ only in what player 1 holds

`Blind ok okRam p0 T s s'` says that the console `s'` is the console `s` except for the buttons of
pad 1 (held now, and held for the next sample) and the bytes of RAM listed in `T`. `ok`
is whatever is known about the buttons of the other run.

`Bus.chk` runs a bus program on `s` and refuses when the program is about to look at one
of the differences: a read of a byte in `T`, a read of a controller port, or a pending
write to $4016 reaching the pads. `Bus.chk_sound` says that a program which passes does
the same on `s'`, and leaves the two consoles related again. Bytes of `T` that the
program overwrites are no longer different. -/

namespace NES

structure Blind (ok : UInt8 → Prop) (okRam : Nat → UInt8 → Prop) (p0 : UInt32) (T : List Nat) (s s' : Console) : Prop where
  hw : s'.hw = s.hw
  regs : s'.regs = s.regs
  bus : s'.bus = s.bus
  size : s'.ram.size = s.ram.size
  ram : ∀ i, i ∉ T → s'.ram[i]! = s.ram[i]!
  /-- what is known about the bytes that differ -/
  ramT : ∀ i, i ∈ T → okRam i s'.ram[i]!
  shift1 : s'.held.shift1 = s.held.shift1
  shift2 : s'.held.shift2 = s.held.shift2
  polls : s'.held.polls = s.held.polls
  pad2 : s'.held.pad2 = s.held.pad2
  next2 : s'.held.next.pad2 = s.held.next.pad2
  nextReset : s'.held.next.reset = s.held.next.reset
  nextPower : s'.held.next.power = s.held.next.power
  reset : s'.held.resetPressed = s.held.resetPressed
  power : s'.held.powerPressed = s.held.powerPressed
  ok1 : ok s'.held.pad1
  okNext : ok s'.held.next.pad1
  /-- once the buttons have been sampled since `p0`, pad 1 holds what was given for this frame -/
  steady : s.held.polls ≠ p0 → s'.held.pad1 = s'.held.next.pad1

namespace Bus

/-- Run a bus program, keeping track of the bytes of RAM that may differ in another run.
`none` means the program was about to look at something that may differ. -/
def chk {α} : Bus α → Console → List Nat → Option (α × Console × List Nat)
  | done a, s, T => some (a, s, T)
  | hw m k, s, T => let r := liftHw m s; (k r.1).chk r.2 T
  | ramGet i k, s, T => if i ∈ T then none else (k s.ram[i]!).chk s T
  | ramSet i v k, s, T =>
    if i < s.ram.size then (k ()).chk (setRam i v s).2 (if T.contains i then T.filter (· != i) else T) else none
  | portRead _ _, _, _ => none
  | sample k, s, T => (k ()).chk (Cpu.sampleHeld s).2 T
  | writes k, s, T =>
    if s.hw.ctl.writePending == 1 then none else (k ()).chk (ControlManager.processWrites s).2 T
  | getBus k, s, T => (k s.bus).chk s T
  | latch v k, s, T => (k ()).chk (latchBus v s).2 T
  | getRegs k, s, T => (k s.regs).chk s T
  | setRegs r k, s, T => (k ()).chk (putRegs r s).2 T

end Bus

namespace Blind

variable {ok : UInt8 → Prop} {okRam : Nat → UInt8 → Prop} {p0 : UInt32} {T : List Nat} {s s' : Console}

theorem liftHw {β} (hb : Blind ok okRam p0 T s s') (m : M β) :
    (liftHw m s').1 = (liftHw m s).1 ∧ Blind ok okRam p0 T (liftHw m s).2 (liftHw m s').2 := by
  rw [liftHw_apply, liftHw_apply, hb.hw]; exact ⟨rfl, { hb with hw := rfl }⟩

theorem latch (hb : Blind ok okRam p0 T s s') (v : UInt8) : Blind ok okRam p0 T (latchBus v s).2 (latchBus v s').2 := by
  cases s; cases s'; exact { hb with bus := rfl }

theorem putRegs (hb : Blind ok okRam p0 T s s') (r : Regs) : Blind ok okRam p0 T (Bus.putRegs r s).2 (Bus.putRegs r s').2 := by
  cases s; cases s'; exact { hb with regs := rfl }

theorem setRam (hb : Blind ok okRam p0 T s s') (i : Nat) (v : UInt8) (hi : i < s.ram.size) :
    Blind ok okRam p0 (T.filter (· != i)) (Bus.setRam i v s).2 (Bus.setRam i v s').2 := by
  cases s; cases s'
  have hsz := hb.size
  have hram := hb.ram
  have hramT := hb.ramT
  simp only at hsz hram hramT hi
  refine { hb with size := ?_, ram := ?_, ramT := ?_ }
  · show (ByteArray.set! _ i v).size = (ByteArray.set! _ i v).size
    rw [ByteArray.size_set!, ByteArray.size_set!]; exact hsz
  · intro j hj
    show (ByteArray.set! _ i v)[j]! = (ByteArray.set! _ i v)[j]!
    rw [ByteArray.getElem!_set! _ _ _ _ hi, ByteArray.getElem!_set! _ _ _ _ (hsz ▸ hi)]
    split
    · rfl
    · rename_i hne
      apply hram
      intro hm
      apply hj
      simp only [List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨hm, fun h => hne h.symm⟩
  · intro j hj
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hj
    show okRam j (ByteArray.set! _ i v)[j]!
    rw [ByteArray.getElem!_set!_ne _ _ _ _ (fun h => hj.2 h.symm)]
    exact hramT j hj.1

theorem sample (hb : Blind ok okRam p0 T s s') : Blind ok okRam p0 T (Cpu.sampleHeld s).2 (Cpu.sampleHeld s').2 := by
  cases s with | mk h r b m held =>
  cases s' with | mk h' r' b' m' held' =>
  have e1 := hb.hw; have e2 := hb.polls
  simp only at e1 e2
  subst e1
  show Blind ok okRam p0 T (if _ then _ else _) (if _ then _ else _)
  simp only [e2]
  split
  · exact { hb with polls := rfl, pad2 := hb.next2, reset := hb.nextReset, power := hb.nextPower, ok1 := hb.okNext, steady := fun _ => rfl }
  · exact hb

theorem writes (hb : Blind ok okRam p0 T s s') (h : (s.hw.ctl.writePending == 1) = false) :
    Blind ok okRam p0 T (ControlManager.processWrites s).2 (ControlManager.processWrites s').2 := by
  cases s with | mk h0 r b m held =>
  cases s' with | mk h' r' b' m' held' =>
  have e1 := hb.hw
  simp only at e1 h
  subst e1
  show Blind ok okRam p0 T ⟨_, _, _, _, ControlManager.strobePads _ _⟩ ⟨_, _, _, _, ControlManager.strobePads _ _⟩
  simp only [ControlManager.strobePads, h]
  exact { hb with hw := rfl }

end Blind

namespace Bus

theorem chk_sound {ok : UInt8 → Prop} {okRam : Nat → UInt8 → Prop} {p0 : UInt32} {α} (p : Bus α) :
    ∀ (s s' : Console) (T : List Nat) (a : α) (s1 : Console) (T1 : List Nat),
      p.chk s T = some (a, s1, T1) → Blind ok okRam p0 T s s' →
      p.run s = (a, s1) ∧ ∃ s1', p.run s' = (a, s1') ∧ Blind ok okRam p0 T1 s1 s1' := by
  induction p with
  | done a =>
    intro s s' T a' s1 T1 h hb
    simp only [chk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, s', rfl, hb⟩
  | hw m k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨e, hb'⟩ := hb.liftHw m
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb'
    refine ⟨?_, s1', ?_, h3⟩
    · simp only [run, CM.bind_apply]; exact h1
    · simp only [run, CM.bind_apply, e]; exact h2
  | ramGet i k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    split at h
    · cases h
    · rename_i hi
      obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb
      refine ⟨?_, s1', ?_, h3⟩
      · simp only [run, CM.bind_apply, CM.get_apply]; exact h1
      · simp only [run, CM.bind_apply, CM.get_apply, hb.ram i hi]; exact h2
  | ramSet i v k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    split at h
    · rename_i hi
      have hb' : Blind ok okRam p0 (if T.contains i then T.filter (· != i) else T) (setRam i v s).2 (setRam i v s').2 := by
        split
        · exact hb.setRam i v hi
        · rename_i hc
          have e : T.filter (· != i) = T := List.filter_eq_self.mpr (fun a ha => by
            simp only [bne_iff_ne, ne_eq]
            rintro rfl
            exact hc (List.contains_iff_mem.mpr ha))
          rw [← e]; exact hb.setRam i v hi
      obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb'
      exact ⟨by simp only [run, CM.bind_apply]; exact h1, s1', by simp only [run, CM.bind_apply]; exact h2, h3⟩
    · cases h
  | portRead a k ih => intro s s' T a s1 T1 h; cases h
  | sample k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb.sample
    exact ⟨by simp only [run, CM.bind_apply]; exact h1, s1', by simp only [run, CM.bind_apply]; exact h2, h3⟩
  | writes k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    split at h
    · cases h
    · rename_i hw
      obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h (hb.writes (by simpa using hw))
      exact ⟨by simp only [run, CM.bind_apply]; exact h1, s1', by simp only [run, CM.bind_apply]; exact h2, h3⟩
  | getBus k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb
    refine ⟨?_, s1', ?_, h3⟩
    · simp only [run, CM.bind_apply, getOpenBus_apply]; exact h1
    · simp only [run, CM.bind_apply, getOpenBus_apply, hb.bus]; exact h2
  | latch v k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h (hb.latch v)
    exact ⟨by simp only [run, CM.bind_apply]; exact h1, s1', by simp only [run, CM.bind_apply]; exact h2, h3⟩
  | getRegs k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h hb
    refine ⟨?_, s1', ?_, h3⟩
    · simp only [run, CM.bind_apply, CM.get_apply]; exact h1
    · simp only [run, CM.bind_apply, CM.get_apply, hb.regs]; exact h2
  | setRegs r k ih =>
    intro s s' T a s1 T1 h hb
    simp only [chk] at h
    obtain ⟨h1, s1', h2, h3⟩ := ih _ _ _ _ _ _ _ h (hb.putRegs r)
    exact ⟨by simp only [run, CM.bind_apply]; exact h1, s1', by simp only [run, CM.bind_apply]; exact h2, h3⟩

end Bus

end NES
