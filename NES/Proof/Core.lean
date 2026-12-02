import NES.Proof.Triples
import Std.Tactic.BVDecide
open Std.Do
set_option linter.deprecated false

/-! # What the hardware cannot change

The program ROM, and whether the PPU's control register asks for NMIs: no hardware code
changes either, except a write to the control register itself. -/

namespace NES

/-- The cartridge's program ROM is `rom`, the PPU's NMI output is `n`, and the PPU is past
the stretch after a reset in which it ignores writes to its registers. -/
abbrev HwCore (rom : ByteArray) (n : Bool) : Assertion (.arg Hw .pure) :=
  fun s => ⌜s.cart.prgRom = rom ∧ s.ppu.control.nmiOnVerticalBlank = n ∧ s.ppu.allowFullPpuAccess = true⌝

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

@[spec] theorem modCpu_core (rom n) (f : Cpu → Cpu) : ⦃HwCore rom n⦄ modCpu f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [modCpu]
  all_goals (simp_all +zetaDelta)

@[spec] theorem modApu_core (rom n) (f : Apu → Apu) : ⦃HwCore rom n⦄ modApu f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [modApu]
  all_goals (simp_all +zetaDelta)

@[spec] theorem modCtl_core (rom n) (f : ControlManager → ControlManager) :
    ⦃HwCore rom n⦄ modCtl f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [modCtl]
  all_goals (simp_all +zetaDelta)

@[spec] theorem modPpu_core (rom n) (f : Ppu → Ppu)
    (h : ∀ p, (f p).control = p.control ∧ (p.allowFullPpuAccess = true → (f p).allowFullPpuAccess = true)) :
    ⦃HwCore rom n⦄ modPpu f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [modPpu]
  all_goals (simp_all +zetaDelta)

@[spec] theorem modCart_core (rom n) (f : Cartridge → Cartridge) (h : ∀ c, (f c).prgRom = c.prgRom) :
    ⦃HwCore rom n⦄ modCart f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [modCart]
  all_goals (simp_all +zetaDelta)

theorem repeatM_core (rom n) (k : Nat) (f : M Unit) (h : ⦃HwCore rom n⦄ f ⦃⇓ _ => HwCore rom n⦄) :
    ⦃HwCore rom n⦄ NES.repeatM k f ⦃⇓ _ => HwCore rom n⦄ := repeatM_spec k f _ h

@[spec] theorem Cpu.setNmiFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.setNmiFlag  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.setNmiFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.clearNmiFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.clearNmiFlag  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.clearNmiFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.setIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.setIrqSource src ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.setIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.clearIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.clearIrqSource src ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.clearIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.hasIrqSource_core (rom : ByteArray) (n : Bool) (src : UInt8) :
    ⦃HwCore rom n⦄ Cpu.hasIrqSource src ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.hasIrqSource, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.runDMATransfer_core (rom : ByteArray) (n : Bool) (offsetValue : UInt8) :
    ⦃HwCore rom n⦄ Cpu.runDMATransfer offsetValue ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.runDMATransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.startDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.startDmcTransfer  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.startDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.stopDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.stopDmcTransfer  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.stopDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Ppu.updateInputState_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.updateInputState  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.updateInputState, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Ppu.processScanlineFirstCycle_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.processScanlineFirstCycle  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.processScanlineFirstCycle, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Ppu.exec_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.exec  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.exec, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

theorem Ppu.dot_core (rom : ByteArray) (n : Bool) :
    ⦃HwCore rom n⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit)
      ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen
  core_side

@[spec] theorem Ppu.run_core (rom : ByteArray) (n : Bool) (runTo : UInt64) :
    ⦃HwCore rom n⦄ Ppu.run runTo ⦃⇓ _ => HwCore rom n⦄ := by
  unfold Ppu.run
  have h := fun k => repeatM_core rom n k _ (Ppu.dot_core rom n)
  mvcgen [getPpu, h]

@[spec] theorem Ppu.updateStatusFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Ppu.updateStatusFlag  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.updateStatusFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Ppu.readRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) :
    ⦃HwCore rom n⦄ Ppu.readRam addr ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.readRam, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Ppu.setMaskRegister_core (rom : ByteArray) (n : Bool) (value : UInt8) :
    ⦃HwCore rom n⦄ Ppu.setMaskRegister value ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Ppu.setMaskRegister, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.startDmcTransfer_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ DeltaModulationChannel.startDmcTransfer  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.startDmcTransfer, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.run_core (rom : ByteArray) (n : Bool) (targetCycle : UInt32) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.run targetCycle ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.run, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.write_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.write addr value ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.write, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.setDmcReadBuffer_core (rom : ByteArray) (n : Bool) (value : UInt8) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.setDmcReadBuffer value ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.setDmcReadBuffer, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.setEnabled_core (rom : ByteArray) (n : Bool) (enabled : Bool) :
    ⦃HwCore rom n⦄ DeltaModulationChannel.setEnabled enabled ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.setEnabled, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem DeltaModulationChannel.processClock_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ DeltaModulationChannel.processClock  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [DeltaModulationChannel.processClock, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.modFc_core (rom : ByteArray) (n : Bool) (f : ApuFrameCounter → ApuFrameCounter) :
    ⦃HwCore rom n⦄ Apu.modFc f ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.modFc, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

set_option maxHeartbeats 2000000 in
@[spec] theorem Apu.frameCounterRun_core (rom : ByteArray) (n : Bool) (cyclesToRun : Int32) :
    ⦃HwCore rom n⦄ Apu.frameCounterRun cyclesToRun ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.frameCounterRun, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.runLoop_core (rom : ByteArray) (n : Bool) (fuel : Nat) (c : Int32) :
    ⦃HwCore rom n⦄ Apu.runLoop fuel c ⦃⇓ _ => HwCore rom n⦄ := by
  induction fuel generalizing c with
  | zero => unfold Apu.runLoop; mvcgen
  | succ fuel ih =>
    unfold Apu.runLoop
    mvcgen [getApu, ih]
    all_goals simp_all

@[spec] theorem Apu.run_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.run  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.run, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.checkNeedToRun_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.checkNeedToRun  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.checkNeedToRun, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.endFrame_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.endFrame  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.endFrame, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.exec_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.exec  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.exec, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.getFrameIrqFlag_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.getFrameIrqFlag  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.getFrameIrqFlag, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.getStatus_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Apu.getStatus  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.getStatus, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.readRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (openBus : UInt8) :
    ⦃HwCore rom n⦄ Apu.readRam addr openBus ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.readRam, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Apu.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ Apu.writeRam addr value ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Apu.writeRam, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem ControlManager.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value : UInt8) :
    ⦃HwCore rom n⦄ ControlManager.writeRam addr value ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [ControlManager.writeRam, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.startCpuCycleHw_core (rom : ByteArray) (n : Bool) (forRead : Bool) :
    ⦃HwCore rom n⦄ Cpu.startCpuCycleHw forRead ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.startCpuCycleHw, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.endCpuCycleHw_core (rom : ByteArray) (n : Bool) (forRead irqDisabled : Bool) :
    ⦃HwCore rom n⦄ Cpu.endCpuCycleHw forRead irqDisabled ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.endCpuCycleHw, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.pollNmi_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.pollNmi  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.pollNmi, getCpu, getPpu, getApu, getCfg, getCtl]
  core_side

@[spec] theorem Cpu.interruptDue_core (rom : ByteArray) (n : Bool)  :
    ⦃HwCore rom n⦄ Cpu.interruptDue  ⦃⇓ _ => HwCore rom n⦄ := by
  mvcgen [Cpu.interruptDue, getCpu, getPpu, getApu, getCfg, getCtl]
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
    ⦃HwCore rom n⦄ Ppu.setControlRegister value openBus ⦃⇓ _ => HwCore rom (value &&& 0x80 != 0)⦄ := by
  mvcgen [Ppu.setControlRegister, getCfg, getPpu, modPpu]
  core_side

/-- What a write to `addr` leaves the NMI output at. -/
def nmiAfter (n : Bool) (addr : UInt16) (value : UInt8) : Bool :=
  if addr < 0x4000 && addr &&& 7 == 0 then value &&& 0x80 != 0 else n

/-- A write to a PPU register: only the control register moves the NMI output. -/
theorem Ppu.writeRam_core (rom : ByteArray) (n : Bool) (addr : UInt16) (value openBus : UInt8) :
    ⦃HwCore rom n⦄ Ppu.writeRam addr value openBus
    ⦃⇓ _ => HwCore rom (if addr != 0x4014 && addr &&& 7 == 0 then value &&& 0x80 != 0 else n)⦄ := by
  mvcgen [Ppu.writeRam, getCfg, getPpu, getCpu, Ppu.setControlRegister_core]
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
    ⦃HwCore rom n⦄ memWriteHw addr value openBus ⦃⇓ _ => HwCore rom (nmiAfter n addr value)⦄ := by
  mvcgen [memWriteHw, Ppu.writeRam_core]
  all_goals first
    | (simp_all +zetaDelta [nmiAfter_other]; done)
    | (intro s h1 h2 h3; rw [← nmiAfter_ppu n addr value (by assumption), h2]; simp_all)

/-- A read of a device; the program ROM answers at `$8000` and above. -/
theorem memReadHw_core (rom : ByteArray) (n : Bool) (addr : UInt16) (openBus : UInt8) :
    ⦃HwCore rom n⦄ memReadHw addr openBus
    ⦃⇓ v s => ⌜s.cart.prgRom = rom ∧ s.ppu.control.nmiOnVerticalBlank = n ∧
      s.ppu.allowFullPpuAccess = true ∧ (addr ≥ 0x8000 → v = rom[(addr.toNat - 0x8000) % rom.size]!)⌝⦄ := by
  mvcgen [memReadHw]
  all_goals first
    | (simp_all +zetaDelta [Cartridge.readRam]; done)
    | (intros; refine ⟨by simp_all, by simp_all, by simp_all, fun h => ?_⟩; exfalso; bv_decide)

end NES
