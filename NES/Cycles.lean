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

end NES
