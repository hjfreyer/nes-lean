import NES.Triples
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

end NES
