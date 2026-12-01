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
def Cpu.core (c : Cpu) : Regs := { a := c.a, x := c.x, y := c.y, sp := c.sp, pc := c.pc, ps := c.ps }

/-- No DMA is running or asked for, and no interrupt is on its way. -/
def Cpu.noDma (c : Cpu) : Prop :=
  c.needHalt = false ∧ c.dmcDmaRunning = false ∧ c.spriteDmaTransfer = false ∧
  c.nmiFlag = false ∧ c.needNmi = false ∧ c.prevNeedNmi = false ∧ c.runIrq = false ∧ c.prevRunIrq = false

/-- What the controller ports hold, as far as a program can tell: the two pads' shift
registers and a write to $4016 that is still on its way to them. -/
structure PadsView where
  pad1 : Controller := {}
  pad2 : Controller := {}
  writePending : UInt8 := 0
  writeValue : UInt8 := 0
  deriving DecidableEq, Inhabited

def ControlManager.view (c : ControlManager) : PadsView :=
  { pad1 := c.pad1, pad2 := c.pad2, writePending := c.writePending, writeValue := c.writeValue }

/-- The hardware's share of `Sees`, together with the open bus value `o` and the state
`v` of the controller ports. -/
abbrev HwSees (k : Cartridge) (g : Regs) (o : UInt8) (v : PadsView) : Assertion (.arg Hw .pure) :=
  fun s => ⌜s.cart = k ∧ s.cpu.core = g ∧ s.cpu.noDma ∧ s.apu.dmc.bytesRemaining = 0 ∧
    s.ppu.control.nmiOnVerticalBlank = false ∧ s.mem.openBus = o ∧ s.ctl.view = v⌝

theorem repeatM_spec (n : Nat) (f : M Unit) (I : Assertion (.arg Hw .pure))
    (h : ⦃I⦄ f ⦃⇓ _ => I⦄) : ⦃I⦄ NES.repeatM n f ⦃⇓ _ => I⦄ := by
  induction n with
  | zero => unfold NES.repeatM; mvcgen
  | succ n ih => unfold NES.repeatM; mvcgen [h, ih]

theorem modCpu_sees (k g o v) (f : Cpu → Cpu) (h : ∀ c, c.noDma → c.core = g → (f c).core = c.core ∧ (f c).noDma) :
    ⦃HwSees k g o v⦄ modCpu f ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.clearNmiFlag_sees (k g o v) : ⦃HwSees k g o v⦄ Cpu.clearNmiFlag ⦃⇓ _ => HwSees k g o v⦄ := by
  unfold Cpu.clearNmiFlag; exact modCpu_sees k g o v _ (fun _ h _ => ⟨rfl, by simp_all [Cpu.noDma]⟩)

/-- The NMI line is never raised while the PPU's NMI output is off. -/
theorem Cpu.setNmiFlag_never (Q : PostCond Unit (.arg Hw .pure)) : ⦃⌜False⌝⦄ Cpu.setNmiFlag ⦃Q⦄ := by
  mvcgen [Cpu.setNmiFlag, modCpu]

/-! ## The PPU -/

namespace Ppu
set_option maxHeartbeats 2000000

/-- Nothing but a write to $2000 changes the control register. -/
macro "ctl_big" f:ident : tactic =>
  `(tactic| (unfold $f; simp only [Id.run, pure, bind]; all_goals simp (config := {maxSteps := 4000000}) [apply_ite Ppu.control, apply_ite Prod.snd]))

@[simp] theorem setOpenBus_control (m v p) : (setOpenBus m v p).control = p.control := by ctl_big setOpenBus
@[simp] theorem readSpriteRam_control (c a p) : (readSpriteRam c a p).2.control = p.control := by ctl_big readSpriteRam
@[simp] theorem writeSpriteRam_control (c a v p) : (writeSpriteRam c a v p).control = p.control := by ctl_big writeSpriteRam
@[simp] theorem incVerticalScrolling_control (p) : (incVerticalScrolling p).control = p.control := by ctl_big incVerticalScrolling
@[simp] theorem incHorizontalScrolling_control (p) : (incHorizontalScrolling p).control = p.control := by ctl_big incHorizontalScrolling
@[simp] theorem setBusAddress_control (a p) : (setBusAddress a p).control = p.control := rfl
@[simp] theorem updateVideoRamAddr_control (p) : (updateVideoRamAddr p).control = p.control := by ctl_big updateVideoRamAddr
@[simp] theorem loadTileInfo_control (c p) : (loadTileInfo c p).control = p.control := by ctl_big loadTileInfo
@[simp] theorem loadSpriteTileInfo_control (c p) : (loadSpriteTileInfo c p).control = p.control := by ctl_big loadSpriteTileInfo
@[simp] theorem drawPixel_control (p) : (drawPixel p).control = p.control := by ctl_big drawPixel
@[simp] theorem processSpriteEvaluationStart_control (p) : (processSpriteEvaluationStart p).control = p.control := by ctl_big processSpriteEvaluationStart
@[simp] theorem processSpriteEvaluationEnd_control (c p) : (processSpriteEvaluationEnd c p).control = p.control := by ctl_big processSpriteEvaluationEnd
@[simp] theorem processSpriteEvaluation_control (c y p) : (processSpriteEvaluation c y p).control = p.control := by ctl_big processSpriteEvaluation
@[simp] theorem processScanline_control (c y k p) : (processScanline c y k p).control = p.control := by ctl_big processScanline
@[simp] theorem setOamCorruptionFlags_control (c p) : (setOamCorruptionFlags c p).control = p.control := by ctl_big setOamCorruptionFlags
@[simp] theorem processOamCorruption_control (c p) : (processOamCorruption c p).control = p.control := by ctl_big processOamCorruption
@[simp] theorem updateState_control (c p) : (updateState c p).control = p.control := by ctl_big updateState
end Ppu


/-- Close what `mvcgen` leaves: plain facts, and "this update keeps the control register". -/
macro "sees_side" : tactic =>
  `(tactic| all_goals first
    | (simp_all +zetaDelta; done)
    | (intro p; simp (config := {maxSteps := 4000000}) [apply_ite Ppu.control]; done)
    | (intros; simp_all (config := {maxSteps := 4000000}) [apply_ite Ppu.control, Cpu.noDma]; done)
    | (intros; simp [ControlManager.view]; done))

theorem Ppu.updateInputState_sees (k g o v) : ⦃HwSees k g o v⦄ Ppu.updateInputState ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Ppu.updateInputState, modCtl]
  all_goals (simp_all +zetaDelta [ControlManager.view])

theorem modPpu_sees (k g o v) (f : Ppu → Ppu) (h : ∀ p, (f p).control = p.control) :
    ⦃HwSees k g o v⦄ modPpu f ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [modPpu]
  all_goals (simp_all +zetaDelta)

theorem modCtl_sees (k g o v) (f : ControlManager → ControlManager) (h : ∀ c, (f c).view = c.view) :
    ⦃HwSees k g o v⦄ modCtl f ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [modCtl]
  all_goals (simp_all +zetaDelta)

theorem Ppu.firstCycle_sees (k g o v) : ⦃HwSees k g o v⦄ Ppu.processScanlineFirstCycle ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Ppu.processScanlineFirstCycle, modPpu_sees, modCtl_sees, getPpu, getCfg, Ppu.updateInputState_sees]
  sees_side

theorem Ppu.exec_sees (k g o v) : ⦃HwSees k g o v⦄ Ppu.exec ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Ppu.exec, modPpu_sees, getPpu, getCfg, Cpu.clearNmiFlag_sees, Cpu.setNmiFlag_never, Ppu.firstCycle_sees]
  sees_side

theorem Ppu.dot_sees (k g o v) :
    ⦃HwSees k g o v⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit) ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Ppu.exec_sees, modPpu]
  sees_side

/-- Catching the PPU up with the CPU changes neither memory nor the registers. -/
theorem Ppu.run_sees (k g o v) (t : UInt64) : ⦃HwSees k g o v⦄ Ppu.run t ⦃⇓ _ => HwSees k g o v⦄ := by
  unfold Ppu.run
  have h := fun n => repeatM_spec n _ (HwSees k g o v) (Ppu.dot_sees k g o v)
  mvcgen [getPpu, h]

/-! ## The audio chip -/

theorem dmcRunLoop_idle (t : UInt32) (fuel : Nat) (d : DeltaModulationChannel) (h : d.bytesRemaining = 0) :
    (DeltaModulationChannel.runLoop t fuel false d).1 = false ∧
    (DeltaModulationChannel.runLoop t fuel false d).2.bytesRemaining = 0 := by
  induction fuel generalizing d with
  | zero => simp [DeltaModulationChannel.runLoop, h]
  | succ fuel ih =>
    unfold DeltaModulationChannel.runLoop
    simp only [Id.run, pure]
    repeat' split
    all_goals first | exact ⟨rfl, h⟩ | (apply ih; simp_all) | (simp_all)

theorem dmcRunLoop_idle_fst (t : UInt32) (fuel : Nat) (d : DeltaModulationChannel) (h : d.bytesRemaining = 0) :
    (DeltaModulationChannel.runLoop t fuel false d).1 = false := (dmcRunLoop_idle t fuel d h).1
theorem dmcRunLoop_idle_snd (t : UInt32) (fuel : Nat) (d : DeltaModulationChannel) (h : d.bytesRemaining = 0) :
    (DeltaModulationChannel.runLoop t fuel false d).2.bytesRemaining = 0 := (dmcRunLoop_idle t fuel d h).2

@[simp] theorem Apu.frameCounterTick_dmc (t : ApuFrameCounter.FrameType) (a : Apu) :
    (Apu.frameCounterTick t a).dmc = a.dmc := by
  unfold Apu.frameCounterTick; split <;> rfl

/-- The CPU is never asked for a sample while the sample channel is idle. -/
theorem Cpu.startDmcTransfer_never (Q : PostCond Unit (.arg Hw .pure)) :
    ⦃⌜False⌝⦄ Cpu.startDmcTransfer ⦃Q⦄ := by
  mvcgen [Cpu.startDmcTransfer, modCpu]

theorem modApu_sees (k g o v) (f : Apu → Apu) (h : ∀ a, a.dmc.bytesRemaining = 0 → (f a).dmc.bytesRemaining = 0) :
    ⦃HwSees k g o v⦄ modApu f ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [modApu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.stopDmcTransfer_sees (k g o v) : ⦃HwSees k g o v⦄ Cpu.stopDmcTransfer ⦃⇓ _ => HwSees k g o v⦄ := by
  unfold Cpu.stopDmcTransfer; exact modCpu_sees k g o v _ (fun c h _ => by unfold Cpu.noDma at h; simp_all [Cpu.noDma, Cpu.core])

theorem Cpu.setIrqSource_sees (k g o v) (src : UInt8) : ⦃HwSees k g o v⦄ Cpu.setIrqSource src ⦃⇓ _ => HwSees k g o v⦄ := by
  unfold Cpu.setIrqSource; exact modCpu_sees k g o v _ (fun _ h _ => ⟨rfl, h⟩)

theorem DeltaModulationChannel.startDmcTransfer_sees (k g o v) :
    ⦃HwSees k g o v⦄ DeltaModulationChannel.startDmcTransfer ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [DeltaModulationChannel.startDmcTransfer, getApu, Cpu.startDmcTransfer_never]
  all_goals (simp_all +zetaDelta)

theorem DeltaModulationChannel.run_sees (k g o v) (t : UInt32) :
    ⦃HwSees k g o v⦄ DeltaModulationChannel.run t ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [DeltaModulationChannel.run, Cpu.startDmcTransfer_never]
  all_goals (simp_all +zetaDelta [dmcRunLoop_idle_fst, dmcRunLoop_idle_snd])

theorem DeltaModulationChannel.processClock_sees (k g o v) :
    ⦃HwSees k g o v⦄ DeltaModulationChannel.processClock ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [DeltaModulationChannel.processClock, getApu, modApu_sees, Cpu.stopDmcTransfer_sees,
    DeltaModulationChannel.startDmcTransfer_sees]
  all_goals simp_all

theorem Apu.modFc_sees (k g o v) (f : ApuFrameCounter → ApuFrameCounter) :
    ⦃HwSees k g o v⦄ Apu.modFc f ⦃⇓ _ => HwSees k g o v⦄ := by
  unfold Apu.modFc; exact modApu_sees k g o v _ (fun _ h => h)

theorem Apu.tick_sees (k g o v) (t : ApuFrameCounter.FrameType) :
    ⦃HwSees k g o v⦄ modApu (Apu.frameCounterTick t) ⦃⇓ _ => HwSees k g o v⦄ :=
  modApu_sees k g o v _ (fun _ h => by simpa using h)

set_option maxHeartbeats 1000000 in
theorem Apu.frameCounterRun_sees (k g o v) (n : Int32) :
    ⦃HwSees k g o v⦄ Apu.frameCounterRun n ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Apu.frameCounterRun, getApu, Apu.modFc_sees, Apu.tick_sees, Cpu.setIrqSource_sees]
  all_goals simp_all

theorem Apu.runLoop_sees (k g o v) (fuel : Nat) (n : Int32) :
    ⦃HwSees k g o v⦄ Apu.runLoop fuel n ⦃⇓ _ => HwSees k g o v⦄ := by
  induction fuel generalizing n with
  | zero => unfold Apu.runLoop; mvcgen
  | succ fuel ih =>
    unfold Apu.runLoop
    mvcgen [Apu.frameCounterRun_sees, modApu_sees, getApu, DeltaModulationChannel.run_sees, ih]
    all_goals simp_all

theorem Apu.run_sees (k g o v) : ⦃HwSees k g o v⦄ Apu.run ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Apu.run, getApu, Apu.runLoop_sees]

theorem Apu.checkNeedToRun_sees (k g o v) : ⦃HwSees k g o v⦄ Apu.checkNeedToRun ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Apu.checkNeedToRun, getApu, modApu_sees, DeltaModulationChannel.processClock_sees]
  all_goals simp_all

theorem Apu.endFrame_sees (k g o v) : ⦃HwSees k g o v⦄ Apu.endFrame ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Apu.endFrame, modApu_sees, DeltaModulationChannel.processClock_sees, Apu.run_sees]
  all_goals simp_all

/-- One audio cycle changes neither memory nor the registers. -/
theorem Apu.exec_sees (k g o v) : ⦃HwSees k g o v⦄ Apu.exec ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Apu.exec, getApu, modApu_sees, Apu.endFrame_sees, Apu.checkNeedToRun_sees, Apu.run_sees]
  all_goals simp_all

end NES
