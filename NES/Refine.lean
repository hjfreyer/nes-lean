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

/-- The bare machine: registers and RAM. The ROM is fixed. -/
structure Bare where
  regs : Regs
  ram : ByteArray

namespace Prog

/-- Run a program on the bare machine. -/
def bare {α} (k : Cartridge) : Prog α → Bare → Option (α × Bare)
  | .done a, b => some (a, b)
  | .getRegs f, b => (f b.regs).bare k b
  | .setRegs r f, b => (f ()).bare k { b with regs := r }
  | .read addr f, b =>
    if (addr < 0x2000 ∨ addr ≥ 0x8000) ∧ b.regs.ps &&& PSFlags.interrupt ≠ 0 then
      (f (busByte b.ram k addr)).bare k b
    else none
  | .write addr v f, b =>
    if addr < 0x2000 ∧ b.regs.ps &&& PSFlags.interrupt ≠ 0 then
      (f ()).bare k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v }
    else none
  | .cycle _, _ => none
  | .takeNmi f, b => (f false).bare k b
  | .quirk _ f, b => (f ()).bare k b

/-- Any program meets a triple whose precondition is false. -/
theorem false_pre {α} (m : CM α) (Q : PostCond α (.arg Console .pure)) : ⦃⌜False⌝⦄ m ⦃Q⦄ := by
  intro s h
  exact absurd h (by simp)

theorem modCpu_regs (k) (g g' : Regs) (f : Cpu → Cpu)
    (h : ∀ c, c.noDma → c.core = g → (f c).core = g' ∧ (f c).noDma) :
    ⦃HwSees k g⦄ modCpu f ⦃⇓ _ => HwSees k g'⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

theorem pollNmi_sees (k g) : ⦃HwSees k g⦄ Cpu.pollNmi ⦃⇓ v => ⌜v = false⌝ ∧ HwSees k g⦄ := by
  have hm : ⦃⌜False⌝⦄ (modCpu fun c => { c with needNmi := false }) ⦃⇓ _ => HwSees k g⦄ := by
    intro s h; exact absurd h (by simp)
  mvcgen [Cpu.pollNmi, getCpu, hm]
  all_goals simp_all +zetaDelta [Cpu.noDma]

/-- If the bare run succeeds, the console does the same. -/
theorem run_bare {α} (k : Cartridge) (p : Prog α) : ∀ (b : Bare) (a : α) (b' : Bare),
    p.bare k b = some (a, b') →
    ⦃Sees b.ram k b.regs⦄ p.run ⦃⇓ v => ⌜v = a⌝ ∧ Sees b'.ram k b'.regs⦄ := by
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
    have hg := liftHw_sees_val b.ram k b.regs b.regs _ _ (getCpu_sees k b.regs)
    have hf' : ∀ c : Cpu, ⦃fun s => ⌜(c.core = b.regs ∧ c.noDma) ∧ (Sees b.ram k b.regs s).down⌝⦄
        (f { a := c.a, x := c.x, y := c.y, sp := c.sp, pc := c.pc, ps := c.ps }).run
        ⦃⇓ v => ⌜v = a⌝ ∧ Sees b'.ram k b'.regs⦄ := by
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
    have hm := liftHw_sees b.ram k b.regs r _ (modCpu_regs k b.regs r
      (fun c => { c with a := r.a, x := r.x, y := r.y, sp := r.sp, pc := r.pc, ps := r.ps })
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma]))
    unfold Prog.run
    mvcgen [hm, hf]
  | read addr f ih =>
    intro b a b' h
    simp only [bare] at h
    split at h
    · rename_i hc
      have hf := ih _ b a b' h
      have hrd := Cpu.memoryRead_bus b.ram k b.regs addr hc.1 hc.2
      unfold Prog.run
      have hf' : ∀ v, ⦃fun s => ⌜v = busByte b.ram k addr ∧ (Sees b.ram k b.regs s).down⌝⦄ (f v).run
          ⦃⇓ v => ⌜v = a⌝ ∧ Sees b'.ram k b'.regs⦄ := by
        intro v s hs
        obtain ⟨rfl, hs⟩ := hs
        exact hf s hs
      mvcgen [hrd, hf']
    · simp at h
  | write addr v f ih =>
    intro b a b' h
    simp only [bare] at h
    split at h
    · rename_i hc
      have hf := ih () _ a b' h
      have hwr := Cpu.memoryWrite_ram b.ram k b.regs addr v hc.1 hc.2
      unfold Prog.run
      mvcgen [hwr, hf]
    · simp at h
  | cycle f ih => intro b a b' h; simp [bare] at h
  | takeNmi f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih false b a b' h
    have hp := liftHw_sees_val b.ram k b.regs b.regs _ _ (pollNmi_sees k b.regs)
    have hf' : ∀ v, ⦃fun s => ⌜v = false ∧ (Sees b.ram k b.regs s).down⌝⦄ (f v).run
        ⦃⇓ v => ⌜v = a⌝ ∧ Sees b'.ram k b'.regs⦄ := by
      intro v s hs
      obtain ⟨rfl, hs⟩ := hs
      exact hf s hs
    unfold Prog.run
    mvcgen [hp, hf']
  | quirk q f ih =>
    intro b a b' h
    simp only [bare] at h
    have hf := ih () b a b' h
    have h1 := liftHw_sees b.ram k b.regs b.regs _ (modCpu_sees k b.regs
      (fun c => if c.runIrq && !c.prevRunIrq then { c with runIrq := false } else c)
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma]))
    have h2 := liftHw_sees b.ram k b.regs b.regs _ (modCpu_sees k b.regs (fun c => { c with prevNeedNmi := false })
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma]))
    have h3 := liftHw_sees b.ram k b.regs b.regs _ (modCpu_sees k b.regs (fun c => { c with prevRunIrq := false, prevNeedNmi := false })
      (fun c h1 _ => by simp_all [Cpu.core, Cpu.noDma]))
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

theorem Cpu.interruptDue_sees (k g) : ⦃HwSees k g⦄ Cpu.interruptDue ⦃⇓ v => ⌜v = false⌝ ∧ HwSees k g⦄ := by
  mvcgen [Cpu.interruptDue, getCpu]
  all_goals simp_all +zetaDelta [Cpu.noDma]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- If the bare machine can run one instruction, the console's `Cpu.exec` does the same
to RAM and the registers, whatever the PPU and the audio are doing, and takes no
interrupt. -/
theorem Cpu.exec_bare (k : Cartridge) (b b' : Bare) (h : b.step k = some b') :
    ⦃Sees b.ram k b.regs⦄ Cpu.exec ⦃⇓ _ => Sees b'.ram k b'.regs⦄ := by
  obtain ⟨u, hi⟩ := Bare.step_eq k b b' h
  have h1 := Prog.run_bare k Cpu.instr b u b' hi
  have h2 : ⦃⌜False⌝⦄ Prog.run Cpu.irq ⦃⇓ _ => Sees b'.ram k b'.regs⦄ := Prog.false_pre _ _
  have hg := liftHw_sees_val b'.ram k b'.regs b'.regs _ _ (interruptDue_sees k b'.regs)
  mvcgen [Cpu.exec, h1, hg, h2]
  all_goals simp_all

set_option maxRecDepth 100000 in
/-- The same for `n` instructions in a row. -/
theorem Cpu.execs_bare (k : Cartridge) (n : Nat) : ∀ (b b' : Bare), Bare.steps k n b = some b' →
    ⦃Sees b.ram k b.regs⦄ Cpu.execs n ⦃⇓ _ => Sees b'.ram k b'.regs⦄ := by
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
