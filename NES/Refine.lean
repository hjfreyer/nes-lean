import NES.Cycles
open Std.Do
set_option linter.deprecated false

/-! # The console agrees with a bare 6502

`Prog.bare` runs an instruction program on nothing but registers, RAM and ROM. It gives
up (`none`) as soon as the program does something that needs the rest of the console: an
access outside RAM and ROM, a bus cycle with the I flag clear, or a look at the cycle
counter. `Prog.run_bare` says that whenever the bare run succeeds, the run on the whole
console does exactly the same to RAM and the registers, for any PPU position and audio
state, as long as nothing can interrupt (`Sees`). -/

namespace NES

namespace Prog

/-- Run a program on the bare machine. -/
def bare {α} (k : Cartridge) : Prog α → Bare → Option (α × Bare)
  | .done a, b => some (a, b)
  | .getRegs f, b => (f b.regs).bare k b
  | .setRegs r f, b => (f ()).bare k { b with regs := r }
  | .read addr f, b =>
    match b.read k addr with
    | some (v, b') => (f v).bare k b'
    | none => none
  | .write addr v f, b =>
    match b.write addr v with
    | some b' => (f ()).bare k b'
    | none => none
  | .cycle _, _ => none
  | .takeNmi f, b => (f false).bare k b
  | .quirk _ f, b => (f ()).bare k b

/-- Any program meets a triple whose precondition is false. -/
theorem false_pre {α} (m : CM α) (Q : PostCond α (.arg Console .pure)) : ⦃⌜False⌝⦄ m ⦃Q⦄ := by
  intro s h
  exact absurd h (by simp)

theorem modCpu_regs (k) (g g' : Regs) (o v) (f : Cpu → Cpu)
    (h : ∀ c, c.noDma → c.core = g → (f c).core = g' ∧ (f c).noDma) :
    ⦃HwSees k g o v⦄ modCpu f ⦃⇓ _ => HwSees k g' o v⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

theorem pollNmi_sees (k g o v) : ⦃HwSees k g o v⦄ Cpu.pollNmi ⦃⇓ x => ⌜x = false⌝ ∧ HwSees k g o v⦄ := by
  have hm : ⦃⌜False⌝⦄ (modCpu fun c => { c with needNmi := false }) ⦃⇓ _ => HwSees k g o v⦄ := by
    intro s h; exact absurd h (by simp)
  mvcgen [Cpu.pollNmi, getCpu, hm]
  all_goals simp_all +zetaDelta [Cpu.noDma]

/-- If the bare run succeeds, the console does the same. -/
theorem run_bare {α} (k : Cartridge) (p : Prog α) : ∀ (b : Bare) (a : α) (b' : Bare),
    p.bare k b = some (a, b') →
    ⦃Sees k b⦄ p.run ⦃⇓ v => ⌜v = a⌝ ∧ Sees k b'⦄ := by
  induction p with
  | done a0 =>
    intro b a b' h
    simp only [bare, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold Prog.run
    mvcgen
  | getRegs f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih b.regs b a b' h
    have hg : ⦃Sees k b⦄ liftHw getCpu ⦃⇓ c => ⌜c.core = b.regs ∧ c.noDma⌝ ∧ Sees k b⦄ :=
      liftHw_sees_val k b b.regs b.bus _ _ (fun v => getCpu_sees k b.regs b.bus v)
    have hf' : ∀ c : Cpu, ⦃fun s => ⌜(c.core = b.regs ∧ c.noDma) ∧ (Sees k b s).down⌝⦄
        (f { a := c.a, x := c.x, y := c.y, sp := c.sp, pc := c.pc, ps := c.ps }).run
        ⦃⇓ v => ⌜v = a⌝ ∧ Sees k b'⦄ := by
      intro c s hs
      obtain ⟨hc, hs⟩ := hs
      have e : ({ a := c.a, x := c.x, y := c.y, sp := c.sp, pc := c.pc, ps := c.ps } : Regs) = b.regs := hc.1
      rw [e]
      exact hf s hs
    unfold Prog.run
    mvcgen [hg, hf']
  | setRegs r f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih () { b with regs := r } a b' h
    have hm : ⦃Sees k b⦄
        liftHw (modCpu fun c => { c with a := r.a, x := r.x, y := r.y, sp := r.sp, pc := r.pc, ps := r.ps })
        ⦃⇓ _ => Sees k { b with regs := r }⦄ :=
      liftHw_sees k b r b.bus _ (fun v => modCpu_regs k b.regs r b.bus v _
        (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma]))
    unfold Prog.run
    mvcgen [hm, hf]
  | read addr f ih =>
    intro b a b' h
    simp only [bare] at h
    split at h
    · rename_i v b1 hr
      have hf := ih v b1 a b' h
      have hrd := Cpu.memoryRead_bare k b addr v b1 hr
      unfold Prog.run
      have hf' : ∀ x, ⦃fun s => ⌜x = v ∧ (Sees k b1 s).down⌝⦄ (f x).run
          ⦃⇓ v => ⌜v = a⌝ ∧ Sees k b'⦄ := by
        intro x s hs
        obtain ⟨rfl, hs⟩ := hs
        exact hf s hs
      mvcgen [hrd, hf']
    · simp at h
  | write addr v f ih =>
    intro b a b' h
    simp only [bare] at h
    split at h
    · rename_i b1 hw
      have hf := ih () b1 a b' h
      have hwr := Cpu.memoryWrite_bare k b addr v b1 hw
      unfold Prog.run
      mvcgen [hwr, hf]
    · simp at h
  | cycle f ih => intro b a b' h; simp [bare] at h
  | takeNmi f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih false b a b' h
    have hp : ⦃Sees k b⦄ liftHw Cpu.pollNmi ⦃⇓ x => ⌜x = false⌝ ∧ Sees k b⦄ :=
      liftHw_sees_val k b b.regs b.bus _ _ (fun v => pollNmi_sees k b.regs b.bus v)
    have hf' : ∀ v, ⦃fun s => ⌜v = false ∧ (Sees k b s).down⌝⦄ (f v).run
        ⦃⇓ v => ⌜v = a⌝ ∧ Sees k b'⦄ := by
      intro v s hs
      obtain ⟨rfl, hs⟩ := hs
      exact hf s hs
    unfold Prog.run
    mvcgen [hp, hf']
  | quirk q f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih () b a b' h
    have hq : ∀ g : Cpu → Cpu, (∀ c, c.noDma → c.core = b.regs → (g c).core = c.core ∧ (g c).noDma) →
        ⦃Sees k b⦄ liftHw (modCpu g) ⦃⇓ _ => Sees k b⦄ :=
      fun g hg => liftHw_sees k b b.regs b.bus _ (fun v => modCpu_sees k b.regs b.bus v g hg)
    have h1 := hq (fun c => if c.runIrq && !c.prevRunIrq then { c with runIrq := false } else c)
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma])
    have h2 := hq (fun c => { c with prevNeedNmi := false }) (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma])
    have h3 := hq (fun c => { c with prevRunIrq := false, prevNeedNmi := false })
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma])
    unfold Prog.run
    cases q <;> mvcgen [h1, h2, h3, hf]

end Prog

/-- One instruction on the bare machine. -/
def Bare.step (k : Cartridge) (b : Bare) : Option Bare := (Cpu.instr.bare k b).map (·.2)

/-- `n` instructions on the bare machine. -/
def Bare.steps (k : Cartridge) : Nat → Bare → Option Bare
  | 0, b => some b
  | n + 1, b => (b.step k).bind (Bare.steps k n)

theorem Bare.step_eq (k : Cartridge) (b b' : Bare) (h : b.step k = some b') :
    ∃ u, Cpu.instr.bare k b = some (u, b') := by
  obtain ⟨⟨u, b2⟩, ho, hb⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u, hb ▸ ho⟩

theorem Bare.steps_succ (k : Cartridge) (n : Nat) (b b' : Bare) (h : Bare.steps k (n + 1) b = some b') :
    ∃ b1, b.step k = some b1 ∧ Bare.steps k n b1 = some b' :=
  Option.bind_eq_some_iff.mp h

theorem Cpu.interruptDue_sees (k g o v) : ⦃HwSees k g o v⦄ Cpu.interruptDue ⦃⇓ x => ⌜x = false⌝ ∧ HwSees k g o v⦄ := by
  mvcgen [Cpu.interruptDue, getCpu]
  all_goals simp_all +zetaDelta [Cpu.noDma]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- If the bare machine can run one instruction, the console's `Cpu.exec` does the same
to RAM and the registers, whatever the PPU and the audio are doing, and takes no
interrupt. -/
theorem Cpu.exec_bare (k : Cartridge) (b b' : Bare) (h : b.step k = some b') :
    ⦃Sees k b⦄ Cpu.exec ⦃⇓ _ => Sees k b'⦄ := by
  obtain ⟨u, hi⟩ := Bare.step_eq k b b' h
  have h1 := Prog.run_bare k Cpu.instr b u b' hi
  have h2 : ⦃⌜False⌝⦄ Prog.run Cpu.irq ⦃⇓ _ => Sees k b'⦄ := Prog.false_pre _ _
  have hg : ⦃Sees k b'⦄ liftHw Cpu.interruptDue ⦃⇓ x => ⌜x = false⌝ ∧ Sees k b'⦄ :=
    liftHw_sees_val k b' b'.regs b'.bus _ _ (fun v => interruptDue_sees k b'.regs b'.bus v)
  mvcgen [Cpu.exec, h1, hg, h2]
  all_goals simp_all

set_option maxRecDepth 100000 in
/-- The same for `n` instructions in a row. -/
theorem Cpu.execs_bare (k : Cartridge) (n : Nat) : ∀ (b b' : Bare), Bare.steps k n b = some b' →
    ⦃Sees k b⦄ Cpu.execs n ⦃⇓ _ => Sees k b'⦄ := by
  induction n with
  | zero =>
    intro b b' h
    simp only [Bare.steps, Option.some.injEq] at h
    subst h
    unfold Cpu.execs
    mvcgen
  | succ n ih =>
    intro b b' h
    obtain ⟨b1, h1, h2⟩ := Bare.steps_succ k n b b' h
    have e1 := Cpu.exec_bare k b b1 h1
    have e2 := ih b1 b' h2
    unfold Cpu.execs
    mvcgen [e1, e2]

end NES
