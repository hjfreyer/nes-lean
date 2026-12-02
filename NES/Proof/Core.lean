import NES.Proof.Triples
import Std.Tactic.BVDecide
open Std.WP

/-! # What the hardware cannot change

The program ROM, and whether the PPU's control register asks for NMIs: no hardware code
changes either, except a write to the control register itself. -/

namespace NES

/-- The cartridge's program ROM is `rom`, the PPU's NMI output is `n`, and the PPU is past
the stretch after a reset in which it ignores writes to its registers. -/
abbrev HwCore (rom : ByteArray) (n : Bool) : Hw → Prop :=
  fun s => s.cart.prgRom = rom ∧ s.ppu.control.nmiOnVerticalBlank = n ∧ s.ppu.allowFullPpuAccess = true

namespace Ppu
set_option maxHeartbeats 2000000

macro "allow_big" f:ident : tactic =>
  `(tactic| (unfold $f; simp only [Id.run, pure, bind]; all_goals simp (config := {maxSteps := 4000000}) [apply_ite Ppu.allowFullPpuAccess, apply_ite Prod.snd]))


@[simp] theorem setOpenBus_allow (m v p) : (setOpenBus m v p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big setOpenBus
@[simp] theorem readSpriteRam_allow (c a p) : (readSpriteRam c a p).2.allowFullPpuAccess = p.allowFullPpuAccess := by allow_big readSpriteRam
@[simp] theorem writeSpriteRam_allow (c a v p) : (writeSpriteRam c a v p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big writeSpriteRam
@[simp] theorem incVerticalScrolling_allow (p) : (incVerticalScrolling p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big incVerticalScrolling
@[simp] theorem incHorizontalScrolling_allow (p) : (incHorizontalScrolling p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big incHorizontalScrolling
@[simp] theorem setBusAddress_allow (a p) : (setBusAddress a p).allowFullPpuAccess = p.allowFullPpuAccess := rfl
@[simp] theorem updateVideoRamAddr_allow (p) : (updateVideoRamAddr p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big updateVideoRamAddr
@[simp] theorem loadTileInfo_allow (c p) : (loadTileInfo c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big loadTileInfo
@[simp] theorem loadSpriteTileInfo_allow (c p) : (loadSpriteTileInfo c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big loadSpriteTileInfo
@[simp] theorem drawPixel_allow (p) : (drawPixel p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big drawPixel
@[simp] theorem processSpriteEvaluationStart_allow (p) : (processSpriteEvaluationStart p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big processSpriteEvaluationStart
@[simp] theorem processSpriteEvaluationEnd_allow (c p) : (processSpriteEvaluationEnd c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big processSpriteEvaluationEnd
@[simp] theorem processSpriteEvaluation_allow (c y p) : (processSpriteEvaluation c y p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big processSpriteEvaluation
@[simp] theorem processScanline_allow (c y k p) : (processScanline c y k p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big processScanline
@[simp] theorem setOamCorruptionFlags_allow (c p) : (setOamCorruptionFlags c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big setOamCorruptionFlags
@[simp] theorem processOamCorruption_allow (c p) : (processOamCorruption c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big processOamCorruption
@[simp] theorem updateState_allow (c p) : (updateState c p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big updateState
end Ppu

macro "core_side" : tactic =>
  `(tactic| all_goals first
    | (simp_all +zetaDelta; done)
    | (intro p; simp (config := {maxSteps := 4000000}) [apply_ite Ppu.control, apply_ite Ppu.allowFullPpuAccess]; done)
    | (intros; simp_all (config := {maxSteps := 4000000}) [apply_ite Ppu.control, apply_ite Ppu.allowFullPpuAccess]; done))

@[spec] theorem modCpu_core (rom n) (f : Cpu → Cpu) : ⦃HwCore rom n⦄ modCpu f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [modCpu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

@[spec] theorem modApu_core (rom n) (f : Apu → Apu) : ⦃HwCore rom n⦄ modApu f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [modApu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

@[spec] theorem modCtl_core (rom n) (f : ControlManager → ControlManager) :
    ⦃HwCore rom n⦄ modCtl f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [modCtl]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

@[spec] theorem modPpu_core (rom n) (f : Ppu → Ppu)
    (h : ∀ p, (f p).control = p.control ∧ (p.allowFullPpuAccess = true → (f p).allowFullPpuAccess = true)) :
    ⦃HwCore rom n⦄ modPpu f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [modPpu]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

@[spec] theorem modCart_core (rom n) (f : Cartridge → Cartridge) (h : ∀ c, (f c).prgRom = c.prgRom) :
    ⦃HwCore rom n⦄ modCart f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [modCart]
  all_goals try assumption
  all_goals (simp_all +zetaDelta)

theorem repeatM_core (rom n) (k : Nat) (f : M Unit) (h : ⦃HwCore rom n⦄ f ⦃fun _ => HwCore rom n⦄) :
    ⦃HwCore rom n⦄ NES.repeatM k f ⦃fun _ => HwCore rom n⦄ := repeatM_spec k f _ h

@[spec] theorem Cpu.setNmiFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.setNmiFlag  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.setNmiFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.clearNmiFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.clearNmiFlag  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.clearNmiFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.setIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.setIrqSource src ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.setIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.clearIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.clearIrqSource src ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.clearIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.hasIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.hasIrqSource src ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.hasIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.runDMATransfer_core (rom : ByteArray) (n : Bool) (offsetValue : UInt8) :
    ⦃HwCore rom n⦄ Cpu.runDMATransfer offsetValue ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.runDMATransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.startDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.startDmcTransfer  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.startDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.stopDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.stopDmcTransfer  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.stopDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Ppu.updateInputState_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.updateInputState  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.updateInputState, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Ppu.processScanlineFirstCycle_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.processScanlineFirstCycle  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.processScanlineFirstCycle, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Ppu.exec_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.exec  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.exec, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

theorem Ppu.dot_core (rom : ByteArray) (n : Bool) :
    ⦃HwCore rom n⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit)
      ⦃fun _ => HwCore rom n⦄ := by
  vcgen
  all_goals try assumption
  core_side

@[spec] theorem Ppu.run_core (rom : ByteArray) (n : Bool) (runTo : UInt64) :
    ⦃HwCore rom n⦄ Ppu.run runTo ⦃fun _ => HwCore rom n⦄ := by
  unfold Ppu.run
  have h := fun k => repeatM_core rom n k _ (Ppu.dot_core rom n)
  vcgen [getPpu, h]
  all_goals try assumption
  all_goals simp_all

@[spec] theorem Ppu.updateStatusFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.updateStatusFlag  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.updateStatusFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Ppu.readRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) :
    ⦃HwCore rom n⦄ Ppu.readRam addr ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.readRam, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Ppu.setMaskRegister_core (rom : ByteArray) (n : Bool) (value : UInt8) :
    ⦃HwCore rom n⦄ Ppu.setMaskRegister value ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Ppu.setMaskRegister, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.startDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ DeltaModulationChannel.startDmcTransfer  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.startDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.run_core (rom : ByteArray) (n : Bool) (targetCycle : UInt32) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.run targetCycle ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.run, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.write_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.write addr value ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.write, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.setDmcReadBuffer_core (rom : ByteArray) (n : Bool) (value : UInt8) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.setDmcReadBuffer value ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.setDmcReadBuffer, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.setEnabled_core (rom : ByteArray) (n : Bool) (enabled : Bool) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.setEnabled enabled ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.setEnabled, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem DeltaModulationChannel.processClock_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ DeltaModulationChannel.processClock  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [DeltaModulationChannel.processClock, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.modFc_core (rom : ByteArray) (n : Bool) (f : ApuFrameCounter → ApuFrameCounter) :
    ⦃HwCore rom n⦄ Apu.modFc f ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.modFc, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

set_option maxHeartbeats 2000000 in
@[spec] theorem Apu.frameCounterRun_core (rom : ByteArray) (n : Bool) (cyclesToRun : Int32) :
    ⦃HwCore rom n⦄ Apu.frameCounterRun cyclesToRun ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.frameCounterRun, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.runLoop_core (rom : ByteArray) (n : Bool) (fuel : Nat) (c : Int32) :
    ⦃HwCore rom n⦄ Apu.runLoop fuel c ⦃fun _ => HwCore rom n⦄ := by
  induction fuel generalizing c with
  | zero => unfold Apu.runLoop; vcgen <;> first | assumption | simp_all
  | succ fuel ih =>
    unfold Apu.runLoop
    vcgen [getApu, ih]
    all_goals try assumption
    all_goals simp_all

@[spec] theorem Apu.run_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.run  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.run, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.checkNeedToRun_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.checkNeedToRun  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.checkNeedToRun, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.endFrame_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.endFrame  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.endFrame, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.exec_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.exec  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.exec, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.getFrameIrqFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.getFrameIrqFlag  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.getFrameIrqFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.getStatus_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.getStatus  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.getStatus, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.readRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (openBus : UInt8) :
    ⦃HwCore rom n⦄ Apu.readRam addr openBus ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.readRam, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Apu.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ Apu.writeRam addr value ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Apu.writeRam, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem ControlManager.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ ControlManager.writeRam addr value ⦃fun _ => HwCore rom n⦄ := by
  vcgen [ControlManager.writeRam, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.startCpuCycleHw_core (rom : ByteArray) (n : Bool) (forRead : Bool) :
    ⦃HwCore rom n⦄ Cpu.startCpuCycleHw forRead ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.startCpuCycleHw, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.endCpuCycleHw_core (rom : ByteArray) (n : Bool) (forRead irqDisabled : Bool) :
    ⦃HwCore rom n⦄ Cpu.endCpuCycleHw forRead irqDisabled ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.endCpuCycleHw, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.pollNmi_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.pollNmi  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.pollNmi, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

@[spec] theorem Cpu.interruptDue_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.interruptDue  ⦃fun _ => HwCore rom n⦄ := by
  vcgen [Cpu.interruptDue, getCpu, getPpu, getApu, getCfg, getCtl]
  all_goals try assumption
  core_side

/-! ## Reads and writes of the devices -/

namespace Ppu
set_option maxHeartbeats 2000000
@[simp] theorem processTmpAddrScrollGlitch_control (c a v m p) :
    (processTmpAddrScrollGlitch c a v m p).control = p.control := by ctl_big processTmpAddrScrollGlitch
@[simp] theorem processTmpAddrScrollGlitch_allow (c a v m p) :
    (processTmpAddrScrollGlitch c a v m p).allowFullPpuAccess = p.allowFullPpuAccess := by
  allow_big processTmpAddrScrollGlitch
@[simp] theorem writePaletteRam_control (a v p) : (writePaletteRam a v p).control = p.control := by
  ctl_big writePaletteRam
@[simp] theorem writePaletteRam_allow (a v p) :
    (writePaletteRam a v p).allowFullPpuAccess = p.allowFullPpuAccess := by allow_big writePaletteRam
end Ppu

@[simp] theorem Cartridge.writeVram_prgRom (c : Cartridge) (a : UInt16) (v : UInt8) :
    (c.writeVram a v).prgRom = c.prgRom := by
  unfold Cartridge.writeVram; repeat' split
  all_goals rfl

@[simp] theorem Cartridge.writeRam_prgRom (c : Cartridge) (a : UInt16) (v : UInt8) :
    (c.writeRam a v).prgRom = c.prgRom := by
  unfold Cartridge.writeRam; split <;> rfl

/-- A write to the control register sets the NMI output from bit 7. -/
theorem Ppu.setControlRegister_core (rom : ByteArray) (n : Bool) (value openBus : UInt8) :
    ⦃HwCore rom n⦄ Ppu.setControlRegister value openBus ⦃fun _ => HwCore rom (value &&& 0x80 != 0)⦄ := by
  vcgen [Ppu.setControlRegister, getCfg, getPpu, modPpu]
  all_goals try assumption
  core_side

/-- What a write to `addr` leaves the NMI output at. -/
def nmiAfter (n : Bool) (addr : UInt16) (value : UInt8) : Bool :=
  if addr < 0x4000 && addr &&& 7 == 0 then value &&& 0x80 != 0 else n

/-- A write to a PPU register: only the control register moves the NMI output. -/
theorem Ppu.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value openBus : UInt8) :
    ⦃HwCore rom n⦄ Ppu.writeRam addr value openBus
    ⦃fun _ => HwCore rom (if addr != 0x4014 && addr &&& 7 == 0 then value &&& 0x80 != 0 else n)⦄ := by
  vcgen [Ppu.writeRam, getCfg, getPpu, getCpu, Ppu.setControlRegister_core]
  all_goals try assumption
  all_goals core_side

theorem nmiAfter_ppu (n : Bool) (addr : UInt16) (value : UInt8)
    (h : (decide (addr < 0x4000) || addr == 0x4014) = true) :
    (if (addr != 0x4014 && addr &&& 7 == 0) = true then value &&& 0x80 != 0 else n) = nmiAfter n addr value := by
  simp only [nmiAfter, bne] at *; bv_decide

theorem nmiAfter_other (n : Bool) (addr : UInt16) (value : UInt8)
    (h : ¬(decide (addr < 0x4000) || addr == 0x4014) = true) : nmiAfter n addr value = n := by
  simp only [nmiAfter]; bv_decide

/-- A write to a device. -/
theorem memWriteHw_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value openBus : UInt8) :
    ⦃HwCore rom n⦄ memWriteHw addr value openBus ⦃fun _ => HwCore rom (nmiAfter n addr value)⦄ := by
  vcgen [memWriteHw, Ppu.writeRam_core]
  all_goals try assumption
  all_goals first
    | (simp_all +zetaDelta [nmiAfter_other]; done)
    | (rw [← nmiAfter_ppu n addr value (by assumption)]; simp_all)

/-- A read of a device; the program ROM answers at `$8000` and above. -/
theorem memReadHw_core (rom : ByteArray) (n : Bool) (addr : UInt16) (openBus : UInt8) :
    ⦃HwCore rom n⦄ memReadHw addr openBus
    ⦃fun v s => s.cart.prgRom = rom ∧ s.ppu.control.nmiOnVerticalBlank = n ∧
      s.ppu.allowFullPpuAccess = true ∧ (addr ≥ 0x8000 → v = rom[(addr.toNat - 0x8000) % rom.size]!)⦄ := by
  vcgen [memReadHw]
  all_goals try assumption
  all_goals first
    | (simp_all +zetaDelta [Cartridge.readRam]; done)
    | (intros; exfalso; bv_decide)

end NES
