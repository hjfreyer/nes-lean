import NES.Cycles
open Std.Do
set_option linter.deprecated false

/-! # Instructions as triples

What one instruction does to RAM and the registers, for any console in which nothing can
disturb it (`Sees`). The PPU's position and the audio state do not appear. -/

namespace NES

abbrev Regs := UInt8 × UInt8 × UInt8 × UInt8 × UInt16 × UInt8

/-- The program lives in ROM or RAM at `addr`. -/
def Code (addr : UInt16) : Prop := addr < 0x2000 ∨ addr ≥ 0x8000

/-- An update of the registers. -/
theorem modCpu_regs (r k) (g g' : Regs) (f : Cpu → Cpu)
    (h : ∀ c, c.noDma → c.core = g → (f c).core = g' ∧ (f c).noDma) :
    ⦃Sees r k g⦄ modCpu f ⦃⇓ _ => Sees r k g'⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

/-- Fetch the byte at the program counter and step past it. -/
theorem Cpu.readByte_spec (r k) (a x y sp : UInt8) (pc : UInt16) (ps : UInt8) (hc : Code pc)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k (a, x, y, sp, pc, ps)⦄ Cpu.readByte
    ⦃⇓ v => ⌜v = busByte r k pc⌝ ∧ Sees r k (a, x, y, sp, pc + 1, ps)⦄ := by
  have hrd := Cpu.memoryRead_bus r k (a, x, y, sp, pc, ps) pc hc hI
  have hpc := modCpu_regs r k (a, x, y, sp, pc, ps) (a, x, y, sp, pc + 1, ps) (fun c => { c with pc := c.pc + 1 })
    (fun c h1 h2 => by simp_all [Cpu.core, Cpu.noDma])
  mvcgen [Cpu.readByte, getCpu]
  rename_i s h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpcv : s.cpu.pc = pc := by simp_all [Cpu.core]
  rw [hpcv]
  mvcgen [hrd, hpc]
  all_goals simp_all [Cpu.core]

/-- Any program meets a triple whose precondition is false: this is how a branch that
cannot be taken is dismissed. -/
theorem false_pre {α} (m : M α) (Q : PostCond α (.arg Console .pure)) : ⦃⌜False⌝⦄ m ⦃Q⦄ := by
  intro s h
  exact absurd h (by simp)

/-- The end of every instruction: no interrupt is taken. -/
theorem Cpu.noInterrupt (r k g) :
    ⦃Sees r k g⦄ (do let c ← getCpu; if c.prevRunIrq || c.prevNeedNmi then Cpu.irq : M Unit) ⦃⇓ _ => Sees r k g⦄ := by
  have h := false_pre Cpu.irq (⇓ _ => Sees r k g)
  mvcgen [getCpu, h]
  all_goals simp_all [Cpu.noDma]

/-- Setting Z and N leaves the I flag alone. -/
theorem znClear_interrupt (ps v : UInt8) :
    Cpu.znClear ps v &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [Cpu.znClear, Cpu.zn, PSFlags.interrupt, PSFlags.zero, PSFlags.negative]
  (repeat' split) <;> bv_decide

set_option maxRecDepth 100000 in
/-- `LDA #v` (opcode $A9). -/
theorem Cpu.exec_lda_imm (r k) (a x y sp : UInt8) (pc : UInt16) (ps v : UInt8)
    (hc : Code pc) (hc1 : Code (pc + 1)) (hI : ps &&& PSFlags.interrupt ≠ 0)
    (hop : busByte r k pc = 0xA9) (hv : busByte r k (pc + 1) = v) :
    ⦃Sees r k (a, x, y, sp, pc, ps)⦄ Cpu.exec
    ⦃⇓ _ => Sees r k (v, x, y, sp, pc + 2, Cpu.znClear ps v)⦄ := by
  have h0 := Cpu.readByte_spec r k a x y sp pc ps hc hI
  have h1 := Cpu.readByte_spec r k a x y sp (pc + 1) ps hc1 hI
  have h2 := modCpu_regs r k (a, x, y, sp, pc + 1 + 1, ps) (v, x, y, sp, pc + 2, Cpu.znClear ps v)
    (fun c => { c with a := v, ps := Cpu.znClear c.ps v })
    (fun c h1 h2 => by simp_all [Cpu.core, Cpu.noDma]; bv_decide)
  have h0' : ⦃Sees r k (a, x, y, sp, pc, ps)⦄ Cpu.getOpCode
      ⦃⇓ v => ⌜v = busByte r k pc⌝ ∧ Sees r k (a, x, y, sp, pc + 1, ps)⦄ := h0
  have hend := Cpu.noInterrupt r k (v, x, y, sp, pc + 2, Cpu.znClear ps v)
  mvcgen [Cpu.exec, h0']
  rename_i s0 hs0 opc mode s1 hs1
  obtain ⟨hopc, hs1⟩ := hs1
  have hmode : mode = .imm := by subst mode; rw [hopc, hop]; rfl
  have hopt : opTable[opc.toNat]! = .lda := by rw [hopc, hop]; rfl
  rw [hmode, hopt]
  simp only [Cpu.fetchOperand, Cpu.execOp, Cpu.getOperandValue, Cpu.setA]
  mvcgen [h1, h2, getCpu]
  all_goals (try simp_all [Cpu.core, Cpu.noDma])
  mvcgen [h2, hend]
  all_goals simp_all [Cpu.core, Cpu.noDma]

end NES
