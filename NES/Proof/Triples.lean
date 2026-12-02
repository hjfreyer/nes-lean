import NES.Proof.Basic
import Std.WP
open Std.WP

/-! # Claims about the console as triples

The console model is one concrete machine. A claim about many consoles at once is a
triple `⦃P⦄ prog ⦃fun _ => Q⦄` over it: from every console satisfying `P`, `prog` ends in one
satisfying `Q`. This file starts with the first fact of that kind that everything else
needs: running the PPU never changes the console's RAM. -/

namespace NES

/-- No DMA is running or asked for, and no interrupt is on its way. -/
def Cpu.noDma (c : Cpu) : Prop :=
  c.needHalt = false ∧ c.dmcDmaRunning = false ∧ c.spriteDmaTransfer = false ∧
  c.nmiFlag = false ∧ c.needNmi = false ∧ c.prevNeedNmi = false ∧ c.runIrq = false ∧ c.prevRunIrq = false

/-- What the hardware knows of the controller ports: a write to $4016 that is still on its
way to the pads. -/
structure PadsView where
  writePending : UInt8 := 0
  writeValue : UInt8 := 0
  deriving DecidableEq, Inhabited

def ControlManager.view (c : ControlManager) : PadsView :=
  { writePending := c.writePending, writeValue := c.writeValue }

/-- The hardware's share of `Sees`, together with the state `v` of the controller ports:
nothing is about to disturb the program. The registers and the bus are not hardware
state, so nothing here mentions them. -/
@[simp] def HwSees (k : Cartridge) (v : PadsView) : Hw → Prop :=
  fun s => s.cart = k ∧ s.cpu.noDma ∧ s.apu.dmc.bytesRemaining = 0 ∧
    s.ppu.control.nmiOnVerticalBlank = false ∧ s.ctl.view = v

/-- What a triple over a state monad says, without the vocabulary of `Std.WP`. -/
theorem triple_iff {σ α : Type} (x : StateM σ α) (P : σ → Prop) (Q : α → σ → Prop) :
    ⦃P⦄ x ⦃Q⦄ ↔ ∀ s, P s → Q (x s).1 (x s).2 :=
  ⟨fun h s hs => h.le_wp s hs, fun h => ⟨fun s hs => h s hs⟩⟩

/-- Use a triple at one state. -/
theorem triple_at {σ α : Type} {x : StateM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (h : ⦃P⦄ x ⦃Q⦄) (s : σ) (hs : P s) : Q (x s).1 (x s).2 := h.le_wp s hs

/-- Prove a triple state by state. -/
theorem triple_of {σ α : Type} {x : StateM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (h : ∀ s, P s → Q (x s).1 (x s).2) : ⦃P⦄ x ⦃Q⦄ := ⟨h⟩

/-- A triple can be applied to a state and a proof of its precondition. -/
instance {σ α : Type} {x : StateM σ α} {P : σ → Prop} {Q : α → σ → Prop} :
    CoeFun (⦃P⦄ x ⦃Q⦄) (fun _ => ∀ s, P s → Q (x s).1 (x s).2) := ⟨triple_at⟩

theorem repeatM_spec (n : Nat) (f : M Unit) (I : Hw → Prop)
    (h : ⦃I⦄ f ⦃fun _ => I⦄) : ⦃I⦄ NES.repeatM n f ⦃fun _ => I⦄ := by
  induction n with
  | zero => unfold NES.repeatM; vcgen <;> first | assumption | simp_all
  | succ n ih => unfold NES.repeatM; vcgen [h, ih] <;> first | assumption | simp_all

theorem modCpu_sees (k v) (f : Cpu → Cpu) (h : ∀ c, c.noDma → (f c).noDma) :
    ⦃HwSees k v⦄ modCpu f ⦃fun _ => HwSees k v⦄ := by
  vcgen [modCpu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem Cpu.clearNmiFlag_sees (k v) : ⦃HwSees k v⦄ Cpu.clearNmiFlag ⦃fun _ => HwSees k v⦄ := by
  unfold Cpu.clearNmiFlag; exact modCpu_sees k v _ (fun _ h => by simp_all [Cpu.noDma])

/-- The NMI line is never raised while the PPU's NMI output is off. -/
theorem Cpu.setNmiFlag_never (Q : Unit → Hw → Prop) : ⦃fun _ => False⦄ Cpu.setNmiFlag ⦃Q⦄ := by
  vcgen [Cpu.setNmiFlag, modCpu]
  all_goals try assumption
  all_goals simp_all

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


/-- Close what `vcgen` leaves: plain facts, and "this update keeps the control register". -/
macro "sees_side" : tactic =>
  `(tactic| all_goals first
    | (simp_all +zetaDelta; done)
    | (intro p; simp (config := {maxSteps := 4000000}) [apply_ite Ppu.control]; done)
    | (intros; simp_all (config := {maxSteps := 4000000}) [apply_ite Ppu.control, Cpu.noDma]; done)
    | (intros; simp [ControlManager.view]; done))

theorem Ppu.updateInputState_sees (k v) : ⦃HwSees k v⦄ Ppu.updateInputState ⦃fun _ => HwSees k v⦄ := by
  vcgen [Ppu.updateInputState, modCtl]
  all_goals try assumption
  all_goals (simp_all +zetaDelta [ControlManager.view])

theorem modPpu_sees (k v) (f : Ppu → Ppu) (h : ∀ p, (f p).control = p.control) :
    ⦃HwSees k v⦄ modPpu f ⦃fun _ => HwSees k v⦄ := by
  vcgen [modPpu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem modCtl_sees (k v) (f : ControlManager → ControlManager) (h : ∀ c, (f c).view = c.view) :
    ⦃HwSees k v⦄ modCtl f ⦃fun _ => HwSees k v⦄ := by
  vcgen [modCtl]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem Ppu.firstCycle_sees (k v) : ⦃HwSees k v⦄ Ppu.processScanlineFirstCycle ⦃fun _ => HwSees k v⦄ := by
  vcgen [Ppu.processScanlineFirstCycle, modPpu_sees, modCtl_sees, getPpu, getCfg, Ppu.updateInputState_sees]
  all_goals try assumption
  sees_side

theorem Ppu.exec_sees (k v) : ⦃HwSees k v⦄ Ppu.exec ⦃fun _ => HwSees k v⦄ := by
  vcgen [Ppu.exec, modPpu_sees, getPpu, getCfg, Cpu.clearNmiFlag_sees, Cpu.setNmiFlag_never, Ppu.firstCycle_sees]
  all_goals try assumption
  sees_side

theorem Ppu.dot_sees (k v) :
    ⦃HwSees k v⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit) ⦃fun _ => HwSees k v⦄ := by
  vcgen [Ppu.exec_sees, modPpu]
  all_goals try assumption
  sees_side

/-- Catching the PPU up with the CPU changes neither memory nor the registers. -/
theorem Ppu.run_sees (k v) (t : UInt64) : ⦃HwSees k v⦄ Ppu.run t ⦃fun _ => HwSees k v⦄ := by
  unfold Ppu.run
  have h := fun n => repeatM_spec n _ (HwSees k v) (Ppu.dot_sees k v)
  vcgen [getPpu, h]
  all_goals try assumption
  all_goals simp_all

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
theorem Cpu.startDmcTransfer_never (Q : Unit → Hw → Prop) :
    ⦃fun _ => False⦄ Cpu.startDmcTransfer ⦃Q⦄ := by
  vcgen [Cpu.startDmcTransfer, modCpu]
  all_goals try assumption
  all_goals simp_all

theorem modApu_sees (k v) (f : Apu → Apu) (h : ∀ a, a.dmc.bytesRemaining = 0 → (f a).dmc.bytesRemaining = 0) :
    ⦃HwSees k v⦄ modApu f ⦃fun _ => HwSees k v⦄ := by
  vcgen [modApu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem Cpu.stopDmcTransfer_sees (k v) : ⦃HwSees k v⦄ Cpu.stopDmcTransfer ⦃fun _ => HwSees k v⦄ := by
  unfold Cpu.stopDmcTransfer; exact modCpu_sees k v _ (fun c h => by unfold Cpu.noDma at h; simp_all [Cpu.noDma])

theorem Cpu.setIrqSource_sees (k v) (src : UInt8) : ⦃HwSees k v⦄ Cpu.setIrqSource src ⦃fun _ => HwSees k v⦄ := by
  unfold Cpu.setIrqSource; exact modCpu_sees k v _ (fun _ h => h)

theorem DeltaModulationChannel.startDmcTransfer_sees (k v) :
    ⦃HwSees k v⦄ DeltaModulationChannel.startDmcTransfer ⦃fun _ => HwSees k v⦄ := by
  vcgen [DeltaModulationChannel.startDmcTransfer, getApu, Cpu.startDmcTransfer_never]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem DeltaModulationChannel.run_sees (k v) (t : UInt32) :
    ⦃HwSees k v⦄ DeltaModulationChannel.run t ⦃fun _ => HwSees k v⦄ := by
  vcgen [DeltaModulationChannel.run, Cpu.startDmcTransfer_never]
  all_goals try assumption
  all_goals (simp_all +zetaDelta [dmcRunLoop_idle_fst, dmcRunLoop_idle_snd])

theorem DeltaModulationChannel.processClock_sees (k v) :
    ⦃HwSees k v⦄ DeltaModulationChannel.processClock ⦃fun _ => HwSees k v⦄ := by
  vcgen [DeltaModulationChannel.processClock, getApu, modApu_sees, Cpu.stopDmcTransfer_sees,
    DeltaModulationChannel.startDmcTransfer_sees]
  all_goals try assumption
  all_goals simp_all

theorem Apu.modFc_sees (k v) (f : ApuFrameCounter → ApuFrameCounter) :
    ⦃HwSees k v⦄ Apu.modFc f ⦃fun _ => HwSees k v⦄ := by
  unfold Apu.modFc; exact modApu_sees k v _ (fun _ h => h)

theorem Apu.tick_sees (k v) (t : ApuFrameCounter.FrameType) :
    ⦃HwSees k v⦄ modApu (Apu.frameCounterTick t) ⦃fun _ => HwSees k v⦄ :=
  modApu_sees k v _ (fun _ h => by simpa using h)

set_option maxHeartbeats 1000000 in
theorem Apu.frameCounterRun_sees (k v) (n : Int32) :
    ⦃HwSees k v⦄ Apu.frameCounterRun n ⦃fun _ => HwSees k v⦄ := by
  vcgen [Apu.frameCounterRun, getApu, Apu.modFc_sees, Apu.tick_sees, Cpu.setIrqSource_sees]
  all_goals try assumption
  all_goals simp_all

theorem Apu.runLoop_sees (k v) (fuel : Nat) (n : Int32) :
    ⦃HwSees k v⦄ Apu.runLoop fuel n ⦃fun _ => HwSees k v⦄ := by
  induction fuel generalizing n with
  | zero => unfold Apu.runLoop; vcgen <;> first | assumption | simp_all
  | succ fuel ih =>
    unfold Apu.runLoop
    vcgen [Apu.frameCounterRun_sees, modApu_sees, getApu, DeltaModulationChannel.run_sees, ih]
    all_goals try assumption
    all_goals simp_all

theorem Apu.run_sees (k v) : ⦃HwSees k v⦄ Apu.run ⦃fun _ => HwSees k v⦄ := by
  vcgen [Apu.run, getApu, Apu.runLoop_sees]
  all_goals try assumption
  all_goals simp_all

theorem Apu.checkNeedToRun_sees (k v) : ⦃HwSees k v⦄ Apu.checkNeedToRun ⦃fun _ => HwSees k v⦄ := by
  vcgen [Apu.checkNeedToRun, getApu, modApu_sees, DeltaModulationChannel.processClock_sees]
  all_goals try assumption
  all_goals simp_all

theorem Apu.endFrame_sees (k v) : ⦃HwSees k v⦄ Apu.endFrame ⦃fun _ => HwSees k v⦄ := by
  vcgen [Apu.endFrame, modApu_sees, DeltaModulationChannel.processClock_sees, Apu.run_sees]
  all_goals try assumption
  all_goals simp_all

/-- One audio cycle changes neither memory nor the registers. -/
theorem Apu.exec_sees (k v) : ⦃HwSees k v⦄ Apu.exec ⦃fun _ => HwSees k v⦄ := by
  vcgen [Apu.exec, getApu, modApu_sees, Apu.endFrame_sees, Apu.checkNeedToRun_sees, Apu.run_sees]
  all_goals try assumption
  all_goals simp_all

end NES
