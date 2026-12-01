import NES.Triples
import Std.Tactic.BVDecide
open Std.Do
set_option linter.deprecated false

namespace NES

/-! ## From the hardware to the console -/

/-- Hardware code does to the console what it does to the hardware: RAM is untouched. -/
theorem liftHw_sees {α} (r k g g') (f : M α) (h : ⦃HwSees k g⦄ f ⦃⇓ _ => HwSees k g'⦄) :
    ⦃Sees r k g⦄ liftHw f ⦃⇓ _ => Sees r k g'⦄ := by
  intro s hs
  have := h s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

/-- The same, keeping a fact about the result. -/
theorem liftHw_sees_val {α} (r k g g') (P : α → Prop) (f : M α)
    (h : ⦃HwSees k g⦄ f ⦃⇓ a => ⌜P a⌝ ∧ HwSees k g'⦄) :
    ⦃Sees r k g⦄ liftHw f ⦃⇓ a => ⌜P a⌝ ∧ Sees r k g'⦄ := by
  intro s hs
  have := h s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

theorem Cpu.sampleHeld_sees (r k g) : ⦃Sees r k g⦄ Cpu.sampleHeld ⦃⇓ _ => Sees r k g⦄ := by
  mvcgen [Cpu.sampleHeld]
  all_goals (simp_all +zetaDelta; split <;> simp_all)

/-! ## CPU cycles -/

theorem ControlManager.processWrites_sees (r k g) :
    ⦃Sees r k g⦄ ControlManager.processWrites ⦃⇓ _ => Sees r k g⦄ := by
  have h := fun f => liftHw_sees r k g g _ (modCtl_sees k g f)
  mvcgen [ControlManager.processWrites, h]
  all_goals simp_all

theorem Cpu.startCpuCycleHw_sees (k g) (forRead : Bool) :
    ⦃HwSees k g⦄ Cpu.startCpuCycleHw forRead ⦃⇓ _ => HwSees k g⦄ := by
  mvcgen [Cpu.startCpuCycleHw, modCpu_sees, getCpu, Ppu.run_sees, Apu.exec_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-- The first half of a CPU cycle only moves the clocks. -/
theorem Cpu.startCpuCycle_sees (r k g) (forRead : Bool) :
    ⦃Sees r k g⦄ Cpu.startCpuCycle forRead ⦃⇓ _ => Sees r k g⦄ := by
  have h := liftHw_sees r k g g _ (Cpu.startCpuCycleHw_sees k g forRead)
  mvcgen [Cpu.startCpuCycle, h, Cpu.sampleHeld_sees, ControlManager.processWrites_sees]
  all_goals simp_all

theorem Cpu.endCpuCycleHw_sees (k g) (forRead : Bool) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃HwSees k g⦄ Cpu.endCpuCycleHw forRead ⦃⇓ _ => HwSees k g⦄ := by
  obtain ⟨a, x, y, sp, pc, ps⟩ := g
  mvcgen [Cpu.endCpuCycleHw, modCpu_sees, getCpu, Ppu.run_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-- The second half of a CPU cycle only moves the clocks, as long as the I flag is set:
no interrupt is latched. -/
theorem Cpu.endCpuCycle_sees (r k g) (forRead : Bool) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.endCpuCycle forRead ⦃⇓ _ => Sees r k g⦄ := by
  have h := liftHw_sees r k g g _ (Cpu.endCpuCycleHw_sees k g forRead hI)
  mvcgen [Cpu.endCpuCycle, h, Cpu.sampleHeld_sees]
  all_goals simp_all


/-! ## Reads and writes of RAM and ROM -/

theorem latchBus_sees (k g) (v : UInt8) : ⦃HwSees k g⦄ latchBus v ⦃⇓ _ => HwSees k g⦄ := by
  mvcgen [latchBus, modMem]
  all_goals (simp_all +zetaDelta)

theorem getCpu_sees (k g) : ⦃HwSees k g⦄ getCpu ⦃⇓ c => ⌜c.core = g ∧ c.noDma⌝ ∧ HwSees k g⦄ := by
  mvcgen [getCpu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.processPendingDma_sees (r k g) (addr : UInt16) :
    ⦃Sees r k g⦄ Cpu.processPendingDma addr ⦃⇓ _ => Sees r k g⦄ := by
  have h1 := liftHw_sees_val r k g g _ _ (getCpu_sees k g)
  have h2 : ⦃⌜False⌝⦄ Cpu.runPendingDma addr ⦃⇓ _ => Sees r k g⦄ := by intro s h; exact absurd h (by simp)
  mvcgen [Cpu.processPendingDma, h1, h2]
  all_goals simp_all [Cpu.noDma]

/-- A read of RAM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_ram (r k g) (addr : UInt16) (h : addr < 0x2000) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = r[(addr &&& 0x07FF).toNat]!⌝ ∧ Sees r k g⦄ := by
  have hend := Cpu.endCpuCycle_sees r k g true hI
  have hl := fun v => liftHw_sees r k g g _ (latchBus_sees k g v)
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hl]
  all_goals simp_all +zetaDelta

/-- A write to RAM takes one cycle, stores the byte, and disturbs nothing else. -/
theorem Cpu.memoryWrite_ram (r k g) (addr : UInt16) (v : UInt8) (h : addr < 0x2000) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryWrite addr v ⦃⇓ _ => Sees (r.set! (addr &&& 0x07FF).toNat v) k g⦄ := by
  have hend := fun r => Cpu.endCpuCycle_sees r k g false hI
  have hl := fun r v => liftHw_sees r k g g _ (latchBus_sees k g v)
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, hl]
  all_goals simp_all +zetaDelta

/-- What a read of RAM or ROM returns. -/
def busByte (r : ByteArray) (k : Cartridge) (addr : UInt16) : UInt8 :=
  if addr < 0x2000 then r[(addr &&& 0x07FF).toNat]! else k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!

theorem memReadHw_rom (k g) (addr : UInt16) (h : addr ≥ 0x8000) :
    ⦃HwSees k g⦄ memReadHw addr ⦃⇓ v => ⌜v = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧ HwSees k g⦄ := by
  have h2 : ¬ addr < 0x4000 := by revert h; bv_decide
  have h3 : ¬ (addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A)) = true := by revert h; bv_decide
  have h5 : addr ≥ 0x4020 := by revert h; bv_decide
  have h6 : ¬ addr = 0x4015 := by revert h; bv_decide
  mvcgen [memReadHw, latchBus, modMem]
  all_goals simp_all +zetaDelta [Cartridge.readRam]

/-- A read of ROM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_rom (r k g) (addr : UInt16) (h : addr ≥ 0x8000) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧ Sees r k g⦄ := by
  have hend := Cpu.endCpuCycle_sees r k g true hI
  have h1 : ¬ addr < 0x2000 := by revert h; bv_decide
  have h4 : ¬ (addr == 0x4016 || addr == 0x4017) = true := by revert h; bv_decide
  have hm := liftHw_sees_val r k g g _ _ (memReadHw_rom k g addr h)
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hm]
  all_goals simp_all +zetaDelta

/-- A read of RAM or ROM. -/
theorem Cpu.memoryRead_bus (r k g) (addr : UInt16) (h : addr < 0x2000 ∨ addr ≥ 0x8000)
    (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = busByte r k addr⌝ ∧ Sees r k g⦄ := by
  unfold busByte
  split
  · exact Cpu.memoryRead_ram r k g addr ‹_› hI
  · exact Cpu.memoryRead_rom r k g addr (by cases h <;> simp_all) hI

end NES
