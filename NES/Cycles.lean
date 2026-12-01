import NES.Triples
import Std.Tactic.BVDecide
open Std.Do
set_option linter.deprecated false

namespace NES

/-! ## CPU cycles -/

theorem ControlManager.processWrites_sees (r k g) :
    ⦃Sees r k g⦄ ControlManager.processWrites ⦃⇓ _ => Sees r k g⦄ := by
  unfold ControlManager.processWrites; exact modCtl_sees r k g _

/-- The first half of a CPU cycle only moves the clocks. -/
theorem Cpu.startCpuCycle_sees (r k g) (forRead : Bool) :
    ⦃Sees r k g⦄ Cpu.startCpuCycle forRead ⦃⇓ _ => Sees r k g⦄ := by
  mvcgen [Cpu.startCpuCycle, modCpu_sees, getCpu, Ppu.run_sees, Apu.exec_sees, ControlManager.processWrites_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-- The second half of a CPU cycle only moves the clocks, as long as the I flag is set:
no interrupt is latched. -/
theorem Cpu.endCpuCycle_sees (r k g) (forRead : Bool) (hI : g.2.2.2.2.2 &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.endCpuCycle forRead ⦃⇓ _ => Sees r k g⦄ := by
  obtain ⟨a, x, y, sp, pc, ps⟩ := g
  mvcgen [Cpu.endCpuCycle, modCpu_sees, getCpu, Ppu.run_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-! ## Reads and writes of RAM -/

theorem Cpu.processPendingDma_sees (r k g) (addr : UInt16) :
    ⦃Sees r k g⦄ Cpu.processPendingDma addr ⦃⇓ _ => Sees r k g⦄ := by
  mvcgen [Cpu.processPendingDma, getCpu, Cpu.startDmcTransfer_never]
  all_goals simp_all [Cpu.noDma]

/-- A read of RAM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_ram (r k g) (addr : UInt16) (h : addr < 0x2000) (hI : g.2.2.2.2.2 &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = r[(addr &&& 0x07FF).toNat]!⌝ ∧ Sees r k g⦄ := by
  have hend := Cpu.endCpuCycle_sees r k g true hI
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, modMem]
  all_goals simp_all +zetaDelta

/-- A write to RAM takes one cycle, stores the byte, and disturbs nothing else. -/
theorem Cpu.memoryWrite_ram (r k g) (addr : UInt16) (v : UInt8) (h : addr < 0x2000) (hI : g.2.2.2.2.2 &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryWrite addr v ⦃⇓ _ => Sees (r.set! (addr &&& 0x07FF).toNat v) k g⦄ := by
  have hend := fun r => Cpu.endCpuCycle_sees r k g false hI
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, modMem]
  all_goals simp_all +zetaDelta

/-- What a read of RAM or ROM returns. -/
def busByte (r : ByteArray) (k : Cartridge) (addr : UInt16) : UInt8 :=
  if addr < 0x2000 then r[(addr &&& 0x07FF).toNat]! else k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!

/-- A read of ROM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_rom (r k g) (addr : UInt16) (h : addr ≥ 0x8000) (hI : g.2.2.2.2.2 &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧ Sees r k g⦄ := by
  have hend := Cpu.endCpuCycle_sees r k g true hI
  have h1 : ¬ addr < 0x2000 := by revert h; bv_decide
  have h2 : ¬ addr < 0x4000 := by revert h; bv_decide
  have h3 : ¬ (addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A)) = true := by revert h; bv_decide
  have h4 : ¬ (addr == 0x4016 || addr == 0x4017) = true := by revert h; bv_decide
  have h5 : addr ≥ 0x4020 := by revert h; bv_decide
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, modMem]
  all_goals simp_all +zetaDelta [Cartridge.readRam]

/-- A read of RAM or ROM. -/
theorem Cpu.memoryRead_bus (r k g) (addr : UInt16) (h : addr < 0x2000 ∨ addr ≥ 0x8000)
    (hI : g.2.2.2.2.2 &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees r k g⦄ Cpu.memoryRead addr ⦃⇓ v => ⌜v = busByte r k addr⌝ ∧ Sees r k g⦄ := by
  unfold busByte
  split
  · exact Cpu.memoryRead_ram r k g addr ‹_› hI
  · exact Cpu.memoryRead_rom r k g addr (by cases h <;> simp_all) hI

end NES
