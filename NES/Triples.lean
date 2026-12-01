import NES.Console
import Std.Do
import Std.Tactic.Do
open Std.Do
set_option linter.deprecated false

/-! # Claims about the console as triples

The console model is one concrete machine. A claim about many consoles at once is a
triple `⦃P⦄ prog ⦃⇓ _ => Q⦄` over it: from every console satisfying `P`, `prog` ends in one
satisfying `Q`. This file starts with the first fact of that kind that everything else
needs: running the PPU never changes the console's RAM. -/

namespace NES

/-- The registers a program can observe. -/
def Cpu.core (c : Cpu) : UInt8 × UInt8 × UInt8 × UInt8 × UInt16 × UInt8 := (c.a, c.x, c.y, c.sp, c.pc, c.ps)

@[simp] theorem Cpu.core_nmiFlag (c : Cpu) (b : Bool) : Cpu.core { c with nmiFlag := b } = c.core := rfl
@[simp] theorem Cpu.core_irqFlag (c : Cpu) (b : UInt8) : Cpu.core { c with irqFlag := b } = c.core := rfl

/-- The memory and the program-visible registers are exactly `m` and `k`. -/
abbrev Sees (m : MemoryManager) (k : UInt8 × UInt8 × UInt8 × UInt8 × UInt16 × UInt8) :
    Assertion (.arg Console .pure) := fun s => ⌜s.mem = m ∧ s.cpu.core = k⌝

theorem repeatM_spec (n : Nat) (f : M Unit) (I : Assertion (.arg Console .pure))
    (h : ⦃I⦄ f ⦃⇓ _ => I⦄) : ⦃I⦄ NES.repeatM n f ⦃⇓ _ => I⦄ := by
  induction n with
  | zero => unfold NES.repeatM; mvcgen
  | succ n ih => unfold NES.repeatM; mvcgen [h, ih]

/-! ## The PPU -/

theorem Ppu.updateInputState_sees (m k) : ⦃Sees m k⦄ Ppu.updateInputState ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Ppu.updateInputState, modCtl]
  all_goals (simp_all +zetaDelta)

theorem modPpu_sees (m k) (f : Ppu → Ppu) : ⦃Sees m k⦄ modPpu f ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [modPpu]
  all_goals (simp_all +zetaDelta)

theorem modCtl_sees (m k) (f : ControlManager → ControlManager) : ⦃Sees m k⦄ modCtl f ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [modCtl]
  all_goals (simp_all +zetaDelta)

theorem Ppu.firstCycle_sees (m k) : ⦃Sees m k⦄ Ppu.processScanlineFirstCycle ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Ppu.processScanlineFirstCycle, modPpu_sees, modCtl_sees, getPpu, getCfg, Ppu.updateInputState_sees]
  all_goals simp_all

theorem Ppu.exec_sees (m k) : ⦃Sees m k⦄ Ppu.exec ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Ppu.exec, modPpu_sees, getPpu, getCfg, Cpu.clearNmiFlag, Cpu.setNmiFlag, modCpu, Ppu.firstCycle_sees]
  all_goals (try simp_all +zetaDelta)

theorem Ppu.dot_sees (m k) :
    ⦃Sees m k⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit) ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Ppu.exec_sees, modPpu]
  all_goals (simp_all +zetaDelta)

/-- Catching the PPU up with the CPU changes neither memory nor the registers. -/
theorem Ppu.run_sees (m k) (t : UInt64) : ⦃Sees m k⦄ Ppu.run t ⦃⇓ _ => Sees m k⦄ := by
  unfold Ppu.run
  have h := fun n => repeatM_spec n _ (Sees m k) (Ppu.dot_sees m k)
  mvcgen [getPpu, h]

/-! ## The audio chip -/

theorem modApu_sees (m k) (f : Apu → Apu) : ⦃Sees m k⦄ modApu f ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [modApu]
  all_goals (simp_all +zetaDelta)

theorem modCpu_sees (m k) (f : Cpu → Cpu) (h : ∀ c, (f c).core = c.core) :
    ⦃Sees m k⦄ modCpu f ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.startDmcTransfer_sees (m k) : ⦃Sees m k⦄ Cpu.startDmcTransfer ⦃⇓ _ => Sees m k⦄ := by
  unfold Cpu.startDmcTransfer; exact modCpu_sees m k _ (fun _ => rfl)

theorem Cpu.stopDmcTransfer_sees (m k) : ⦃Sees m k⦄ Cpu.stopDmcTransfer ⦃⇓ _ => Sees m k⦄ := by
  unfold Cpu.stopDmcTransfer; exact modCpu_sees m k _ (fun c => by (repeat' split) <;> rfl)

theorem Cpu.setIrqSource_sees (m k) (src : UInt8) : ⦃Sees m k⦄ Cpu.setIrqSource src ⦃⇓ _ => Sees m k⦄ := by
  unfold Cpu.setIrqSource; exact modCpu_sees m k _ (fun _ => rfl)

theorem DeltaModulationChannel.startDmcTransfer_sees (m k) :
    ⦃Sees m k⦄ DeltaModulationChannel.startDmcTransfer ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [DeltaModulationChannel.startDmcTransfer, getApu, Cpu.startDmcTransfer_sees]

theorem DeltaModulationChannel.run_sees (m k) (t : UInt32) :
    ⦃Sees m k⦄ DeltaModulationChannel.run t ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [DeltaModulationChannel.run, Cpu.startDmcTransfer_sees]
  all_goals (simp_all +zetaDelta)

theorem DeltaModulationChannel.processClock_sees (m k) :
    ⦃Sees m k⦄ DeltaModulationChannel.processClock ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [DeltaModulationChannel.processClock, getApu, modApu_sees, Cpu.stopDmcTransfer_sees,
    DeltaModulationChannel.startDmcTransfer_sees]
  all_goals simp_all

theorem Apu.frameCounterRun_sees (m k) (n : Int32) :
    ⦃Sees m k⦄ Apu.frameCounterRun n ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Apu.frameCounterRun, getApu, Apu.modFc, modApu_sees, Cpu.setIrqSource_sees]
  all_goals simp_all

theorem Apu.runLoop_sees (m k) (fuel : Nat) (n : Int32) :
    ⦃Sees m k⦄ Apu.runLoop fuel n ⦃⇓ _ => Sees m k⦄ := by
  induction fuel generalizing n with
  | zero => unfold Apu.runLoop; mvcgen
  | succ fuel ih =>
    unfold Apu.runLoop
    mvcgen [Apu.frameCounterRun_sees, modApu_sees, getApu, DeltaModulationChannel.run_sees, ih]
    all_goals simp_all

theorem Apu.run_sees (m k) : ⦃Sees m k⦄ Apu.run ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Apu.run, getApu, Apu.runLoop_sees]

theorem Apu.checkNeedToRun_sees (m k) : ⦃Sees m k⦄ Apu.checkNeedToRun ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Apu.checkNeedToRun, getApu, modApu_sees, DeltaModulationChannel.processClock_sees]
  all_goals simp_all

theorem Apu.endFrame_sees (m k) : ⦃Sees m k⦄ Apu.endFrame ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Apu.endFrame, modApu_sees, DeltaModulationChannel.processClock_sees, Apu.run_sees]
  all_goals simp_all

/-- One audio cycle changes neither memory nor the registers. -/
theorem Apu.exec_sees (m k) : ⦃Sees m k⦄ Apu.exec ⦃⇓ _ => Sees m k⦄ := by
  mvcgen [Apu.exec, getApu, modApu_sees, Apu.endFrame_sees, Apu.checkNeedToRun_sees, Apu.run_sees]
  all_goals simp_all

end NES
