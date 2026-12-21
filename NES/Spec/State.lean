module


@[expose] public section
/-!
# Machine state of the NES, laid out the way Mesen lays it out

This is a port of the NES core of Mesen 2.1.1 (`third_party/Mesen2/Core/NES`). Each
structure here mirrors one Mesen class and keeps Mesen's field names, so the Lean code can
be read next to the C++.

What is kept is everything that can change what the console does next: CPU, PPU, APU,
both DMA units, the controller ports, the cartridge and the reset and power buttons.
What is left out is the PC side of the emulator: debugger hooks, cheats, movies, rewind,
save states, video filters, audio mixing, HD packs, overclocking and the "remove sprite
limit" style enhancements.

Fixed choices (each is one console out of the ones Mesen can emulate):

* NTSC timing, 2C02 PPU, front-loading NES (`NesConsoleType::Nes001`).
* Two standard controllers and nothing in the expansion port.
-/

namespace NES

/-- The hardware accuracy switches of Mesen's `NesConfig`, with Mesen's default values.
The purely cosmetic and PC-side settings are not modelled. -/
structure Config where
  enableOamDecay : Bool := false
  enablePpuOamRowCorruption : Bool := false
  enablePpuSpriteEvalBug : Bool := false
  disableOamAddrBug : Bool := false
  disablePaletteRead : Bool := false
  disablePpu2004Reads : Bool := false
  enablePpu2000ScrollGlitch : Bool := false
  enablePpu2006ScrollGlitch : Bool := false
  restrictPpuAccessOnFirstFrame : Bool := false
  enableDmcSampleDuplicationGlitch : Bool := false
  disablePpuReset : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- Addressing modes, in the order of Mesen's `NesAddrMode`. -/
inductive AddrMode where
  | none | acc | imp | imm | rel
  | zero | abs | zeroX | zeroY
  | ind | indX | indY | indYW
  | absX | absXW | absY | absYW
  | other
  deriving DecidableEq, Repr, Inhabited

/-- Mesen's `_instAddrMode >= NesAddrMode::Zero`: the operand is an address. -/
def AddrMode.isMem : AddrMode → Bool
  | .none | .acc | .imp | .imm | .rel => false
  | _ => true

namespace PSFlags
def carry : UInt8 := 0x01
def zero : UInt8 := 0x02
def interrupt : UInt8 := 0x04
def decimal : UInt8 := 0x08
def brk : UInt8 := 0x10
def reserved : UInt8 := 0x20
def overflow : UInt8 := 0x40
def negative : UInt8 := 0x80
end PSFlags

namespace IRQSource
def external : UInt8 := 1
def frameCounter : UInt8 := 2
def dmc : UInt8 := 4
end IRQSource

/-- The registers: what a program computes with. They are kept in `Console.regs`, apart
from the hardware, so that hardware code cannot look at them. -/
structure Regs where
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  sp : UInt8 := 0
  pc : UInt16 := 0
  ps : UInt8 := 0
  deriving Inhabited, DecidableEq, Repr

/-- `NesCpu` without the registers: the clock, the interrupt lines and the DMA state. -/
structure Cpu where
  /-- The CPU cycle under way, counted from 0 at the first cycle after a reset. Mesen's
  `_cycleCount` is a `uint64_t` that the reset sets to -1, so that the first cycle wraps it
  round to 0; here the reset sets `cycleStarted` to false instead, and the first cycle sets
  it back without counting. Nothing reads the count between the two.

  The clocks and counters that only go up (this one, both master clocks, the PPU's frame
  count and the stamps taken from them) are `Nat`s, not Mesen's fixed-width integers: the
  hardware has no such counter to overflow. Mesen's 64-bit clocks would take thousands of
  years to wrap, and its 32-bit frame count a little over two. -/
  cycleCount : Nat := 0
  /-- False from a reset until the first cycle after it starts. A console that has not been
  reset yet counts from 0, as Mesen's does. -/
  cycleStarted : Bool := true
  irqFlag : UInt8 := 0
  nmiFlag : Bool := false
  masterClock : Nat := 0
  ppuOffset : UInt8 := 0
  needHalt : Bool := false
  spriteDmaTransfer : Bool := false
  dmcDmaRunning : Bool := false
  abortDmcDma : Bool := false
  needDummyRead : Bool := false
  spriteDmaOffset : UInt8 := 0
  irqMask : UInt8 := 0
  prevRunIrq : Bool := false
  runIrq : Bool := false
  prevNmiFlag : Bool := false
  prevNeedNmi : Bool := false
  needNmi : Bool := false
  deriving Inhabited, DecidableEq

inductive Mirroring where
  | horizontal | vertical | screenAOnly | screenBOnly | fourScreens
  deriving DecidableEq, Repr, Inhabited

/-- The cartridge: `BaseMapper` specialised to mapper 0 (NROM). -/
structure Cartridge where
  prgRom : ByteArray
  chrRom : ByteArray
  /-- 8 KB of CHR RAM, present when there is no CHR ROM. -/
  chrRam : ByteArray
  /-- RAM at $6000-$7FFF. Empty when the board has none, as for Super Mario Bros. -/
  workRam : ByteArray
  nametableRam : ByteArray
  mirroring : Mirroring
  deriving Inhabited, DecidableEq

structure PpuControlFlags where
  backgroundPatternAddr : UInt16 := 0
  spritePatternAddr : UInt16 := 0
  verticalWrite : Bool := false
  largeSprites : Bool := false
  secondaryPpu : Bool := false
  nmiOnVerticalBlank : Bool := false
  deriving Inhabited, DecidableEq

structure PpuMaskFlags where
  grayscale : Bool := false
  backgroundMask : Bool := false
  spriteMask : Bool := false
  backgroundEnabled : Bool := false
  spritesEnabled : Bool := false
  intensifyRed : Bool := false
  intensifyGreen : Bool := false
  intensifyBlue : Bool := false
  deriving Inhabited, DecidableEq

structure PpuStatusFlags where
  spriteOverflow : Bool := false
  sprite0Hit : Bool := false
  verticalBlank : Bool := false
  deriving Inhabited, DecidableEq

structure TileInfo where
  tileAddr : UInt16 := 0
  lowByte : UInt8 := 0
  highByte : UInt8 := 0
  paletteOffset : UInt8 := 0
  deriving Inhabited, DecidableEq

structure SpriteInfo where
  horizontalMirror : Bool := false
  backgroundPriority : Bool := false
  spriteX : UInt8 := 0
  lowByte : UInt8 := 0
  highByte : UInt8 := 0
  paletteOffset : UInt8 := 0
  deriving Inhabited, DecidableEq

def zeroBytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- `BaseNesPpu` / `NesPpu`. Not kept: `_minimumDraw*Cycle`, `_paletteRamMask` and
`_intensifyColorBits`, which Mesen caches but which are functions of `mask`; the fields
used only by the "remove sprite limit" option; the second output buffer. -/
structure Ppu where
  masterClock : Nat := 0
  cycle : UInt32 := 0
  scanline : Int32 := 0
  videoRamAddr : UInt16 := 0
  tmpVideoRamAddr : UInt16 := 0
  highBitShift : UInt16 := 0
  lowBitShift : UInt16 := 0
  spriteRamAddr : UInt8 := 0
  openBus : UInt8 := 0
  xScroll : UInt8 := 0
  enableOamDecay : Bool := false
  needStateUpdate : Bool := false
  renderingEnabled : Bool := false
  prevRenderingEnabled : Bool := false
  sprite0Visible : Bool := false
  spriteCount : UInt8 := 0
  secondaryOamAddr : UInt8 := 0
  oamCopybuffer : UInt8 := 0
  spriteInRange : Bool := false
  sprite0Added : Bool := false
  spriteAddrH : UInt8 := 0
  spriteAddrL : UInt8 := 0
  overflowBugCounter : UInt8 := 0
  oamCopyDone : Bool := false
  paletteRam : ByteArray := zeroBytes 0x20
  secondarySpriteRam : ByteArray := zeroBytes 0x20
  tile : TileInfo := {}
  ppuBusAddress : UInt16 := 0
  currentTilePalette : UInt8 := 0
  previousTilePalette : UInt8 := 0
  updateVramAddrDelay : UInt8 := 0
  spriteIndex : UInt32 := 0
  frameCount : Nat := 0
  updateVramAddr : UInt16 := 0
  preventVblFlag : Bool := false
  writeToggle : Bool := false
  control : PpuControlFlags := {}
  mask : PpuMaskFlags := {}
  spriteRam : ByteArray := zeroBytes 0x100
  /-- One flag per dot 0-256: some sprite of this scanline covers the dot. -/
  hasSprite : ByteArray := zeroBytes 257
  spriteTiles : Array SpriteInfo := Array.replicate 8 {}
  needVideoRamIncrement : Bool := false
  allowFullPpuAccess : Bool := false
  memoryReadBuffer : UInt8 := 0
  statusFlags : PpuStatusFlags := {}
  ignoreVramRead : UInt32 := 0
  openBusDecayStamp : Array Nat := Array.replicate 8 0
  oamDecayCycles : Array Nat := Array.replicate 0x40 0
  /-- `_corruptOamRow[32]` as a bit mask. -/
  corruptOamRow : UInt32 := 0
  /-- The picture: 256 x 240 colour indexes (the value read from palette RAM, before the
  greyscale and emphasis bits of the mask register are applied). -/
  outputBuffer : ByteArray := zeroBytes (256 * 240)
  deriving Inhabited, DecidableEq

structure ApuLengthCounter where
  /-- The triangle's counter survives a reset (Mesen's `_channel == Triangle`). -/
  isTriangle : Bool := false
  newHaltValue : Bool := false
  enabled : Bool := false
  halt : Bool := false
  counter : UInt8 := 0
  reloadValue : UInt8 := 0
  previousValue : UInt8 := 0
  deriving Inhabited, DecidableEq

structure ApuEnvelope where
  constantVolume : Bool := false
  volume : UInt8 := 0
  start : Bool := false
  divider : Int8 := 0
  counter : UInt8 := 0
  lengthCounter : ApuLengthCounter := {}
  deriving Inhabited, DecidableEq

/-- `ApuTimer`. `lastOutput` is the level the channel last sent to the mixer. -/
structure ApuTimer where
  previousCycle : UInt32 := 0
  timer : UInt16 := 0
  period : UInt16 := 0
  lastOutput : UInt8 := 0
  deriving Inhabited, DecidableEq

structure SquareChannel where
  isChannel1 : Bool := false
  envelope : ApuEnvelope := {}
  timer : ApuTimer := {}
  duty : UInt8 := 0
  dutyPos : UInt8 := 0
  sweepEnabled : Bool := false
  sweepPeriod : UInt8 := 0
  sweepNegate : Bool := false
  sweepShift : UInt8 := 0
  reloadSweep : Bool := false
  sweepDivider : UInt8 := 0
  sweepTargetPeriod : UInt32 := 0
  realPeriod : UInt16 := 0
  deriving Inhabited, DecidableEq

structure TriangleChannel where
  lengthCounter : ApuLengthCounter := { isTriangle := true }
  timer : ApuTimer := {}
  linearCounter : UInt8 := 0
  linearCounterReload : UInt8 := 0
  linearReloadFlag : Bool := false
  linearControlFlag : Bool := false
  sequencePosition : UInt8 := 0
  deriving Inhabited, DecidableEq

structure NoiseChannel where
  envelope : ApuEnvelope := {}
  timer : ApuTimer := {}
  shiftRegister : UInt16 := 1
  modeFlag : Bool := false
  deriving Inhabited, DecidableEq

structure DeltaModulationChannel where
  timer : ApuTimer := {}
  sampleAddr : UInt16 := 0
  sampleLength : UInt16 := 0
  outputLevel : UInt8 := 0
  irqEnabled : Bool := false
  loopFlag : Bool := false
  currentAddr : UInt16 := 0
  bytesRemaining : UInt16 := 0
  readBuffer : UInt8 := 0
  bufferEmpty : Bool := true
  shiftRegister : UInt8 := 0
  bitsRemaining : UInt8 := 0
  silenceFlag : Bool := true
  needToRun : Bool := false
  disableDelay : UInt8 := 0
  transferStartDelay : UInt8 := 0
  deriving Inhabited, DecidableEq

structure ApuFrameCounter where
  previousCycle : Int32 := 0
  currentStep : UInt32 := 0
  /-- 0: 4-step mode, 1: 5-step mode. -/
  stepMode : UInt32 := 0
  inhibitIRQ : Bool := false
  blockFrameCounterTick : UInt8 := 0
  newValue : Int16 := 0
  writeDelayCounter : Int8 := 0
  irqFlag : Bool := false
  irqFlagClearClock : Nat := 0
  deriving Inhabited, DecidableEq

/-- `NesApu`. Mesen runs the APU lazily: `currentCycle` counts CPU cycles and the channels
catch up to it (`previousCycle`) only when something could observe the difference. The
port keeps that scheme so that it can be compared with Mesen field by field. -/
structure Apu where
  apuEnabled : Bool := true
  needToRun : Bool := false
  previousCycle : UInt32 := 0
  currentCycle : UInt32 := 0
  square1 : SquareChannel := { isChannel1 := true }
  square2 : SquareChannel := {}
  triangle : TriangleChannel := {}
  noise : NoiseChannel := {}
  dmc : DeltaModulationChannel := {}
  frameCounter : ApuFrameCounter := {}
  deriving Inhabited, DecidableEq

/-- A standard controller (`NesController`). `stateBuffer` holds the buttons in the order
the pad shifts them out: A, B, Select, Start, Up, Down, Left, Right from bit 0. The
buttons the pad is seeing right now are kept apart, in `Console.held`. -/
structure Controller where
  strobe : Bool := false
  stateBuffer : UInt8 := 0
  deriving Inhabited, DecidableEq

/-- Everything a person can do to the console during one frame. -/
structure Input where
  pad1 : UInt8 := 0
  pad2 : UInt8 := 0
  reset : Bool := false
  power : Bool := false
  deriving Inhabited, Repr, DecidableEq

/-- `NesControlManager` with its two pads. `pollCounter` counts the times the console has
sampled what the person is holding: it does so when the PPU reaches scanline 241, as
Mesen does. -/
structure ControlManager where
  writeAddr : UInt16 := 0
  writeValue : UInt8 := 0
  writePending : UInt8 := 0
  pollCounter : UInt32 := 0
  lagCounter : UInt32 := 0
  wasInputRead : Bool := false
  deriving Inhabited, DecidableEq

/-- The parts of the power-on state that real hardware leaves to chance. The defaults are
what Mesen uses with its default settings: RAM cleared, a fixed palette, a fixed
CPU/PPU clock alignment. -/
structure PowerOn where
  internalRam : ByteArray := zeroBytes 0x800
  nametableRam : ByteArray := zeroBytes 0x800
  workRam : ByteArray := ByteArray.empty
  chrRam : ByteArray := zeroBytes 0x2000
  spriteRam : ByteArray := zeroBytes 0x100
  secondarySpriteRam : ByteArray := zeroBytes 0x20
  paletteRam : ByteArray := ByteArray.mk #[
    0x09, 0x01, 0x00, 0x01, 0x00, 0x02, 0x02, 0x0D, 0x08, 0x10, 0x08, 0x24, 0x00, 0x00, 0x04, 0x2C,
    0x09, 0x01, 0x34, 0x03, 0x00, 0x04, 0x00, 0x14, 0x08, 0x3A, 0x00, 0x02, 0x00, 0x20, 0x2C, 0x08]
  /-- PPU status bit 7 at power-on. -/
  verticalBlank : Bool := false
  /-- Master clock offset of the PPU, 0-3. -/
  ppuOffset : UInt8 := 1
  /-- Master clock offset of the CPU, 0-11. -/
  cpuOffset : UInt8 := 0
  deriving Inhabited, DecidableEq

/-- The console's hardware: everything except the 2 KB of RAM and the buttons being held.
The PPU, the APU and the cartridge are written against this state alone, so by their
types they cannot depend on RAM or on the buttons. -/
structure Hw where
  cfg : Config := {}
  cpu : Cpu := {}
  ppu : Ppu := {}
  apu : Apu := {}
  cart : Cartridge
  ctl : ControlManager := {}
  deriving Inhabited, DecidableEq

/-- The controllers and the person holding them. `next` is what the person is holding.
`pad1`, `pad2`, `resetPressed` and `powerPressed` are what the console saw when it last
sampled them (`pressed` in Mesen's controllers, and its `SystemActionManager`); `polls` is
`pollCounter` at that moment. `shift1` and `shift2` are the pads' strobe lines and shift
registers. Everything that knows which buttons are down is here, and none of it is in
`Hw`. -/
structure Held where
  next : Input := {}
  pad1 : UInt8 := 0
  pad2 : UInt8 := 0
  shift1 : Controller := {}
  shift2 : Controller := {}
  resetPressed : Bool := false
  powerPressed : Bool := false
  polls : UInt32 := 0
  deriving Inhabited, DecidableEq

/-- The whole console (`NesConsole`), in three parts.

* `hw`: the devices, everything with behaviour of its own.
* `regs` and `bus`: the CPU's registers and the value last driven on the data bus
  (Mesen's open bus).
* `ram` and `held`: the 2 KB of console RAM, and the buttons.

Hardware code runs in `M` and sees only `hw`. Whatever it needs from the other parts it
is handed as an argument, so every dependence of the devices on the program's data is
visible at a call site. -/
structure Console where
  hw : Hw
  regs : Regs := {}
  bus : UInt8 := 0
  ram : ByteArray := zeroBytes 0x800
  held : Held := {}
  deriving Inhabited, DecidableEq

namespace Console
@[inline] abbrev cfg (s : Console) : Config := s.hw.cfg
@[inline] abbrev cpu (s : Console) : Cpu := s.hw.cpu
@[inline] abbrev ppu (s : Console) : Ppu := s.hw.ppu
@[inline] abbrev apu (s : Console) : Apu := s.hw.apu
@[inline] abbrev cart (s : Console) : Cartridge := s.hw.cart
@[inline] abbrev ctl (s : Console) : ControlManager := s.hw.ctl
end Console

/-- The port is written as state-passing code so that it reads like the C++. `M` is for
code that only needs the hardware, `CM` for code that also touches RAM or the buttons. -/
abbrev M := StateM Hw
abbrev CM := StateM Console

/-- Run hardware code on the console. The registers, the bus, RAM and the buttons are
neither read nor changed. -/
@[inline] def liftHw {α} (f : M α) : CM α := fun s =>
  match s with
  | ⟨hw, regs, bus, ram, held⟩ => let (a, hw) := f hw; (a, ⟨hw, regs, bus, ram, held⟩)

instance : MonadLift M CM := ⟨liftHw⟩

@[inline] def b2u8 (b : Bool) : UInt8 := if b then 1 else 0

/-- Run `f` `n` times. -/
def repeatM (n : Nat) (f : M Unit) : M Unit :=
  match n with
  | 0 => pure ()
  | n + 1 => do f; repeatM n f

@[inline] def modCpu (f : Cpu → Cpu) : M Unit := modify fun s => { s with cpu := f s.cpu }
@[inline] def modPpu (f : Ppu → Ppu) : M Unit := modify fun s => { s with ppu := f s.ppu }
@[inline] def modApu (f : Apu → Apu) : M Unit := modify fun s => { s with apu := f s.apu }
@[inline] def modCtl (f : ControlManager → ControlManager) : M Unit :=
  modify fun s => { s with ctl := f s.ctl }
@[inline] def modCart (f : Cartridge → Cartridge) : M Unit :=
  modify fun s => { s with cart := f s.cart }

@[inline] def getCpu : M Cpu := return (← get).cpu
@[inline] def getPpu : M Ppu := return (← get).ppu
@[inline] def getApu : M Apu := return (← get).apu
@[inline] def getCfg : M Config := return (← get).cfg
@[inline] def getCtl : M ControlManager := return (← get).ctl

/-- `NesMemoryManager::GetOpenBus`. -/
@[inline] def getOpenBus : CM UInt8 := return (← get).bus

/-- Latch a value on the open bus. -/
@[inline] def latchBus (value : UInt8) : CM Unit :=
  modify fun s => match s with
    | ⟨hw, regs, _, ram, held⟩ => ⟨hw, regs, value, ram, held⟩

namespace Cpu
@[inline] def setNmiFlag : M Unit := modCpu fun c => { c with nmiFlag := true }
@[inline] def clearNmiFlag : M Unit := modCpu fun c => { c with nmiFlag := false }
@[inline] def setIrqSource (src : UInt8) : M Unit :=
  modCpu fun c => { c with irqFlag := c.irqFlag ||| src }
@[inline] def clearIrqSource (src : UInt8) : M Unit :=
  modCpu fun c => { c with irqFlag := c.irqFlag &&& ~~~src }
@[inline] def hasIrqSource (src : UInt8) : M Bool := return ((← getCpu).irqFlag &&& src) != 0

/-- `NesCpu::RunDMATransfer`: a write to $4014 asks for an OAM DMA. -/
def runDMATransfer (offsetValue : UInt8) : M Unit :=
  modCpu fun c => { c with spriteDmaTransfer := true, spriteDmaOffset := offsetValue, needHalt := true }

/-- `NesCpu::StartDmcTransfer`. -/
def startDmcTransfer : M Unit :=
  modCpu fun c => { c with dmcDmaRunning := true, needDummyRead := true, needHalt := true }

/-- `NesCpu::StopDmcTransfer`. -/
def stopDmcTransfer : M Unit :=
  modCpu fun c =>
    if c.dmcDmaRunning then
      if c.needHalt then
        { c with dmcDmaRunning := false, needDummyRead := false, needHalt := false }
      else { c with abortDmcDma := true }
    else c
end Cpu

end NES
