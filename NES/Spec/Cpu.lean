module

public import NES.Spec.OpTable
public import NES.Spec.Ppu
public import NES.Spec.Prog
public import NES.Spec.Apu

@[expose] public section

/-!
# Controllers, the CPU bus and the CPU (`NesControlManager`, `NesMemoryManager`, `NesCpu`)

The CPU is stepped one bus cycle at a time. Every read or write, including the dummy
ones the 6502 performs, first advances the master clock, runs the PPU up to it and
clocks the APU (`startCpuCycle`), then touches the bus, then runs the PPU for the rest of
the cycle and samples the interrupt lines (`endCpuCycle`). OAM DMA and DMC DMA steal
cycles in front of a read (`processPendingDma`).
-/

namespace NES

local macro_rules | `($x <<< $y) => `(binop% HShiftLeft.hShiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(binop% HShiftRight.hShiftRight $x $y)

/-! ## Controller ports -/

namespace ControlManager

/-- `NesController::ReadRam`: shift one button out. While the strobe is high the pad
keeps reloading, so A is returned every time. After eight reads the pad returns 1s. -/
def padRead (pressed : UInt8) (pad : Controller) : UInt8 × Controller :=
  let pad := if pad.strobe then { pad with stateBuffer := pressed } else pad
  (pad.stateBuffer &&& 0x01, { pad with stateBuffer := (pad.stateBuffer >>> 1) ||| 0x80 })

/-- `BaseControlDevice::StrobeProcessWrite`: the pad latches its buttons when the strobe
falls. -/
def padStrobe (value pressed : UInt8) (pad : Controller) : Controller :=
  let strobe := value &&& 0x01 == 0x01
  if pad.strobe && !strobe then { pad with strobe := strobe, stateBuffer := pressed }
  else { pad with strobe := strobe }

/-- `NesControlManager::ReadRam` as a function of the controllers: `bus` is the open bus
value. The top three bits are not driven and keep the open bus value. -/
def readPort (addr : UInt16) (bus : UInt8) (h : Held) : UInt8 × Held :=
  let base := bus &&& 0xE0
  if addr == 0x4016 then
    let (v, pad) := padRead h.pad1 h.shift1
    (base ||| v, { h with shift1 := pad })
  else
    let (v, pad) := padRead h.pad2 h.shift2
    (base ||| v, { h with shift2 := pad })

/-- The hardware's part of a read of $4016 or $4017: it notes that the program looked. -/
def noteRead (c : ControlManager) : ControlManager := { c with wasInputRead := true }

/-- `NesControlManager::ReadRam`: a CPU read of $4016 or $4017. -/
def readRam (addr : UInt16) : CM UInt8 :=
  modifyGet fun s => match s with
    | ⟨hw, regs, bus, ram, held⟩ =>
      let (v, held) := readPort addr bus held
      (v, ⟨{ hw with ctl := noteRead hw.ctl }, regs, bus, ram, held⟩)

/-- `NesControlManager::WriteRam`: a CPU write to $4016. The OUT pins only change at the
start of a "put" cycle, one or two CPU cycles later. -/
def writeRam (addr : UInt16) (value : UInt8) : M Unit := do
  let odd := (← getCpu).cycleCount &&& 0x01 != 0
  modCtl fun c => { c with writeAddr := addr, writeValue := value, writePending := if odd then 1 else 2 }

/-- `NesControlManager::ProcessWrites`, the hardware's part: a pending write to $4016 comes
one cycle closer. -/
def stepWrites (c : ControlManager) : ControlManager :=
  if c.writePending > 0 then { c with writePending := c.writePending - 1 } else c

/-- `NesControlManager::ProcessWrites`, the controllers' part: when the count runs out the
write reaches the pads. -/
def strobePads (c : ControlManager) (h : Held) : Held :=
  if c.writePending == 1 then
    { h with shift1 := padStrobe c.writeValue h.pad1 h.shift1, shift2 := padStrobe c.writeValue h.pad2 h.shift2 }
  else h

/-- `NesControlManager::ProcessWrites`. -/
def processWrites : CM Unit :=
  modify fun s => match s with
    | ⟨hw, regs, bus, ram, held⟩ =>
      ⟨{ hw with ctl := stepWrites hw.ctl }, regs, bus, ram, strobePads hw.ctl held⟩

end ControlManager

/-! ## The CPU bus -/

/-- `NesMemoryManager::Read` for the devices: whatever answers at `addr` outside RAM and
the controller ports. `openBus` is the value on the data bus, which shows through where
nothing drives a bit. -/
def memReadHw (addr : UInt16) (openBus : UInt8) : M UInt8 := do
  if addr < 0x4000 then Ppu.readRam addr
  else if addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A) then Apu.readRam addr openBus
  else if addr >= 0x4020 then pure ((fun (s : Hw) => s.cart.readRam addr openBus) (← get))
  else pure openBus

/-- `NesMemoryManager::Read`: RAM and the controller ports are answered here, the rest by
the devices. The value is latched on the open bus, except for $4015, which does not reach
the external bus. -/
def memRead (addr : UInt16) : CM UInt8 := do
  if addr < 0x2000 then
    let value := (← get).ram[(addr &&& 0x07FF).toNat]!
    latchBus value
    return value
  else if addr == 0x4016 || addr == 0x4017 then
    let value ← ControlManager.readRam addr
    latchBus value
    return value
  else
    let value ← liftHw (memReadHw addr (← getOpenBus))
    if addr != 0x4015 then
      latchBus value
    return value

/-- `NesMemoryManager::Write` for the devices. `openBus` is the value on the data bus
before the write. -/
def memWriteHw (addr : UInt16) (value openBus : UInt8) : M Unit := do
  if addr < 0x4000 || addr == 0x4014 then Ppu.writeRam addr value openBus
  else if addr < 0x4014 || addr == 0x4015 || addr == 0x4017 then Apu.writeRam addr value
  else if addr == 0x4016 then ControlManager.writeRam addr value
  else if addr >= 0x4020 then modCart fun c => c.writeRam addr value

/-- `NesMemoryManager::Write`. -/
def memWrite (addr : UInt16) (value : UInt8) : CM Unit := do
  if addr < 0x2000 then
    modify fun s => match s with
      | ⟨hw, regs, bus, ram, held⟩ => ⟨hw, regs, bus, ram.set! (addr &&& 0x07FF).toNat value, held⟩
  else liftHw (memWriteHw addr value (← getOpenBus))
  latchBus value

namespace Cpu

def nmiVector : UInt16 := 0xFFFA
def resetVector : UInt16 := 0xFFFC
def irqVector : UInt16 := 0xFFFE

/-! ## Cycles -/

/-- If the PPU has just reached the point where the console samples the buttons, take
what the person is holding. -/
@[inline] def sampleHeld : CM Unit :=
  modify fun s =>
    if s.hw.ctl.pollCounter != s.held.polls then
      match s with
      | ⟨hw, regs, bus, ram, held⟩ =>
        ⟨hw, regs, bus, ram, { held with
          pad1 := held.next.pad1, pad2 := held.next.pad2
          resetPressed := held.next.reset, powerPressed := held.next.power
          polls := hw.ctl.pollCounter }⟩
    else s

/-- The hardware's part of `StartCpuCycle`. On NTSC a cycle is 12 master clocks; a read
samples the bus one master clock later than a write drives it. -/
def startCpuCycleHw (forRead : Bool) : M Unit := do
  modCpu fun c => { c with
    masterClock := c.masterClock + (if forRead then 5 else 7)
    cycleCount := if c.cycleStarted then c.cycleCount + 1 else c.cycleCount
    cycleStarted := true }
  Ppu.run ((fun (c : Cpu) => c.masterClock - c.ppuOffset.toNat) (← getCpu))
  -- `NesConsole::ProcessCpuClock`
  Apu.exec

/-- `StartCpuCycle`: the first half of a CPU cycle. -/
def startCpuCycle (forRead : Bool) : CM Unit := do
  liftHw (startCpuCycleHw forRead)
  sampleHeld
  ControlManager.processWrites

/-- The hardware's part of `EndCpuCycle`. `irqDisabled` is the CPU's I flag: the one bit
of the registers the interrupt logic looks at. -/
def endCpuCycleHw (forRead irqDisabled : Bool) : M Unit := do
  modCpu fun c => { c with masterClock := c.masterClock + (if forRead then 7 else 5) }
  Ppu.run ((fun (c : Cpu) => c.masterClock - c.ppuOffset.toNat) (← getCpu))
  modCpu fun c =>
    { c with
      -- the internal NMI signal goes high the cycle after the edge is seen
      prevNeedNmi := c.needNmi
      needNmi := c.needNmi || (!c.prevNmiFlag && c.nmiFlag)
      prevNmiFlag := c.nmiFlag
      -- the IRQ line as it was at the end of the second-to-last cycle is what counts
      prevRunIrq := c.runIrq
      runIrq := (c.irqFlag &&& c.irqMask) > 0 && !irqDisabled }

/-- `EndCpuCycle`: the second half of a CPU cycle, where the interrupt lines are sampled. -/
def endCpuCycle (forRead : Bool) : CM Unit := do
  liftHw (endCpuCycleHw forRead ((← get).regs.ps &&& PSFlags.interrupt != 0))
  sampleHeld

/-- `ProcessDmaRead`: one DMA read. If the CPU was halted while reading $4000-$401F, the
DMA also reads the CPU's internal registers ($4015-$4017), with their side effects. -/
def processDmaRead (addr prevReadAddress : UInt16) (enableInternalRegReads : Bool) : CM (UInt8 × UInt16) := do
  if !enableInternalRegReads then
    let val ← if addr >= 0x4000 && addr <= 0x401F then getOpenBus else memRead addr
    return (val, addr)
  else
    let internalAddr := 0x4000 ||| (addr &&& 0x1F)
    let isSameAddress := internalAddr == addr
    let mut val : UInt8 := 0
    if internalAddr == 0x4015 then
      val ← memRead internalAddr
      if !isSameAddress then
        discard <| memRead addr
    else if internalAddr == 0x4016 || internalAddr == 0x4017 then
      if prevReadAddress == internalAddr then
        -- the pad does not see a second read of the same register in a row
        val ← getOpenBus
      else
        val ← memRead internalAddr
      if !isSameAddress then
        -- bus conflict between the pad and the byte the DMA reads
        let obMask : UInt8 := 0xE0
        let externalValue ← memRead addr
        val := (externalValue &&& obMask) ||| ((val &&& ~~~obMask) &&& (externalValue &&& ~~~obMask))
    else
      val ← memRead addr
    return (val, internalAddr)

/-- The first lines of every DMA cycle: one more of the DMC's halt and alignment cycles
is used up. -/
def dmaProcessCycle : CM Unit := do
  modCpu fun c =>
    if c.abortDmcDma then
      { c with dmcDmaRunning := false, abortDmcDma := false, needDummyRead := false, needHalt := false }
    else if c.needHalt then { c with needHalt := false }
    else if c.needDummyRead then { c with needDummyRead := false }
    else c
  startCpuCycle true

/-- The `while` loop of `ProcessPendingDma`. -/
def dmaLoop (readAddress : UInt16) (enableInternalRegReads skipDummyReads : Bool) :
    Nat → UInt16 → UInt16 → UInt8 → UInt8 → CM Unit
  | 0, _, _, _, _ => pure ()
  | fuel + 1, prevReadAddress, spriteDmaCounter, spriteReadAddr, readValue => do
    let c ← getCpu
    if c.dmcDmaRunning || c.spriteDmaTransfer then
      let getCycle := c.cycleCount &&& 0x01 == 0
      if getCycle then
        if c.dmcDmaRunning && !c.needHalt && !c.needDummyRead then
          -- the DMC's read
          dmaProcessCycle
          let (v, prev) ← processDmaRead (← getApu).dmc.currentAddr prevReadAddress enableInternalRegReads
          endCpuCycle true
          modCpu fun c => { c with dmcDmaRunning := false, abortDmcDma := false }
          DeltaModulationChannel.setDmcReadBuffer v
          dmaLoop readAddress enableInternalRegReads skipDummyReads fuel prev spriteDmaCounter spriteReadAddr v
        else if c.spriteDmaTransfer then
          -- an OAM DMA read
          dmaProcessCycle
          let addr := c.spriteDmaOffset.toUInt16 * 0x100 + spriteReadAddr.toUInt16
          let (v, prev) ← processDmaRead addr prevReadAddress enableInternalRegReads
          endCpuCycle true
          dmaLoop readAddress enableInternalRegReads skipDummyReads fuel prev (spriteDmaCounter + 1) (spriteReadAddr + 1) v
        else
          -- the DMC is waiting for its halt or dummy cycle
          dmaProcessCycle
          if !skipDummyReads then
            discard <| memRead readAddress
          endCpuCycle true
          dmaLoop readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress spriteDmaCounter spriteReadAddr readValue
      else
        if c.spriteDmaTransfer && spriteDmaCounter &&& 0x01 != 0 then
          -- an OAM DMA write
          dmaProcessCycle
          memWrite 0x2004 readValue
          endCpuCycle true
          if spriteDmaCounter + 1 == 0x200 then
            modCpu fun c => { c with spriteDmaTransfer := false }
          dmaLoop readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress (spriteDmaCounter + 1) spriteReadAddr readValue
        else
          -- alignment cycle
          dmaProcessCycle
          if !skipDummyReads then
            discard <| memRead readAddress
          endCpuCycle true
          dmaLoop readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress spriteDmaCounter spriteReadAddr readValue

/-- `ProcessPendingDma` once a DMA has been asked for. The CPU is halted on the read of
`readAddress`, which is repeated on the idle cycles. -/
def runPendingDma (readAddress : UInt16) : CM Unit := do
  let c ← getCpu
  let enableInternalRegReads := readAddress &&& 0xFFE0 == 0x4000
  let isInputAddr := readAddress == 0x4016 || readAddress == 0x4017
  -- a DMC read of the same register hides the CPU's read from the pads
  let skipFirstInputClock :=
    enableInternalRegReads && c.dmcDmaRunning && isInputAddr &&
      (← getApu).dmc.currentAddr &&& 0x1F == readAddress &&& 0x1F
  -- on the NES only the first idle read of $4016/$4017 clocks the pad
  let skipDummyReads := isInputAddr
  modCpu fun c => { c with needHalt := false }
  startCpuCycle true
  let abort := (← getCpu).abortDmcDma
  if abort && isInputAddr then
    pure ()
  else if !skipFirstInputClock then
    discard <| memRead readAddress
  endCpuCycle true
  if (← getCpu).abortDmcDma then
    modCpu fun c => { c with dmcDmaRunning := false, abortDmcDma := false }
    if !(← getCpu).spriteDmaTransfer then
      modCpu fun c => { c with needDummyRead := false }
      return
  dmaLoop readAddress enableInternalRegReads skipDummyReads 2048 readAddress 0 0 0

/-- `ProcessPendingDma`: before a read, run any DMA that has been requested. -/
def processPendingDma (readAddress : UInt16) : CM Unit := do
  if (← liftHw getCpu).needHalt then
    runPendingDma readAddress

/-- `NesCpu::MemoryRead`: one read cycle. -/
def memoryRead (addr : UInt16) : CM UInt8 := do
  processPendingDma addr
  startCpuCycle true
  let value ← memRead addr
  endCpuCycle true
  return value

/-- `NesCpu::MemoryWrite`: one write cycle. -/
def memoryWrite (addr : UInt16) (value : UInt8) : CM Unit := do
  startCpuCycle false
  memWrite addr value
  endCpuCycle false

/-! ## Registers and flags -/

@[inline] def setFlags (flags : UInt8) : Prog Unit := modRegs fun c => { c with ps := c.ps ||| flags }
@[inline] def clearFlags (flags : UInt8) : Prog Unit := modRegs fun c => { c with ps := c.ps &&& ~~~flags }
@[inline] def checkFlag (flag : UInt8) : Prog Bool := return (← getRegs).ps &&& flag == flag

/-- `SetZeroNegativeFlags`: sets, never clears. -/
@[inline] def zn (ps value : UInt8) : UInt8 :=
  if value == 0 then ps ||| PSFlags.zero
  else if value &&& 0x80 != 0 then ps ||| PSFlags.negative
  else ps

/-- Clear Z and N, then set them from `value` (`SetRegister`). -/
@[inline] def znClear (ps value : UInt8) : UInt8 :=
  zn (ps &&& ~~~(PSFlags.zero ||| PSFlags.negative)) value

@[inline] def setA (value : UInt8) : Prog Unit := modRegs fun c => { c with a := value, ps := znClear c.ps value }
@[inline] def setX (value : UInt8) : Prog Unit := modRegs fun c => { c with x := value, ps := znClear c.ps value }
@[inline] def setY (value : UInt8) : Prog Unit := modRegs fun c => { c with y := value, ps := znClear c.ps value }
@[inline] def setSP (value : UInt8) : Prog Unit := modRegs fun c => { c with sp := value }
@[inline] def setPC (value : UInt16) : Prog Unit := modRegs fun c => { c with pc := value }
/-- `SetPS`: the B and unused bits are not stored. -/
@[inline] def setPS (value : UInt8) : Prog Unit := modRegs fun c => { c with ps := value &&& 0xCF }

/-! ## Fetching -/

def getOpCode : Prog UInt8 := do
  let v ← busRead (← getRegs).pc
  modRegs fun c => { c with pc := c.pc + 1 }
  return v

def dummyRead : Prog Unit := do
  discard <| busRead (← getRegs).pc

def readByte : Prog UInt8 := do
  let v ← busRead (← getRegs).pc
  modRegs fun c => { c with pc := c.pc + 1 }
  return v

def readWord : Prog UInt16 := do
  let lo ← readByte
  let hi ← readByte
  return (hi.toUInt16 <<< 8) ||| lo.toUInt16

def memoryReadWord (addr : UInt16) : Prog UInt16 := do
  let lo ← busRead addr
  let hi ← busRead (addr + 1)
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

def push (value : UInt8) : Prog Unit := do
  busWrite ((← getRegs).sp.toUInt16 + 0x100) value
  modRegs fun c => { c with sp := c.sp - 1 }

def pushWord (value : UInt16) : Prog Unit := do
  push (value >>> 8).toUInt8
  push value.toUInt8

def pop : Prog UInt8 := do
  modRegs fun c => { c with sp := c.sp + 1 }
  busRead (0x100 + (← getRegs).sp.toUInt16)

def popWord : Prog UInt16 := do
  let lo ← pop
  let hi ← pop
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- Read a zero page pointer; it wraps inside the zero page. -/
def readZeroPagePointer (zero : UInt8) : Prog UInt16 := do
  if zero == 0xFF then
    let lo ← busRead 0xFF
    let hi ← busRead 0x00
    return lo.toUInt16 ||| (hi.toUInt16 <<< 8)
  else memoryReadWord zero.toUInt16

@[inline] def pageCrossed (base : UInt16) (index : UInt8) : Bool :=
  (base + index.toUInt16) &&& 0xFF00 != base &&& 0xFF00

/-- `GetAbsXAddr` / `GetAbsYAddr` / the tail of `GetIndYAddr`: add the index. The 6502
reads from the address before the carry into the high byte: always for instructions that
write (`dummyRead`), and only when a page is crossed for instructions that read. -/
def indexedAddr (baseAddr : UInt16) (index : UInt8) (dummyRead : Bool) : Prog UInt16 := do
  let crossed := pageCrossed baseAddr index
  if crossed || dummyRead then
    discard <| busRead (baseAddr + index.toUInt16 - (if crossed then 0x100 else 0))
  return baseAddr + index.toUInt16

/-- `FetchOperand`: read the operand bytes and work out the effective address. -/
def fetchOperand (mode : AddrMode) : Prog UInt16 := do
  match mode with
  | .acc | .imp => dummyRead; return 0
  | .imm | .rel => return (← readByte).toUInt16
  | .zero => return (← readByte).toUInt16
  | .zeroX =>
    let value ← readByte
    discard <| busRead value.toUInt16
    return (value + (← getRegs).x).toUInt16
  | .zeroY =>
    let value ← readByte
    discard <| busRead value.toUInt16
    return (value + (← getRegs).y).toUInt16
  | .ind => readWord
  | .indX =>
    let zero ← readByte
    discard <| busRead zero.toUInt16
    readZeroPagePointer (zero + (← getRegs).x)
  | .indY =>
    let addr ← readZeroPagePointer (← readByte)
    indexedAddr addr (← getRegs).y false
  | .indYW =>
    let addr ← readZeroPagePointer (← readByte)
    indexedAddr addr (← getRegs).y true
  | .abs => readWord
  | .absX => do let base ← readWord; indexedAddr base (← getRegs).x false
  | .absXW => do let base ← readWord; indexedAddr base (← getRegs).x true
  | .absY => do let base ← readWord; indexedAddr base (← getRegs).y false
  | .absYW => do let base ← readWord; indexedAddr base (← getRegs).y true
  | .other | .none => return 0

/-- `GetOperandValue`. -/
def getOperandValue (mode : AddrMode) (operand : UInt16) : Prog UInt8 :=
  if mode.isMem then busRead operand else pure operand.toUInt8

/-! ## Instructions -/

/-- `ADD`: binary add with carry. The 2A03 has no decimal mode. -/
def add (value : UInt8) : Prog Unit :=
  modRegs fun c =>
    let result : UInt16 := c.a.toUInt16 + value.toUInt16 + (c.ps &&& PSFlags.carry).toUInt16
    let r := result.toUInt8
    let ps := c.ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.overflow ||| PSFlags.zero)
    let ps := if ~~~(c.a ^^^ value) &&& (c.a ^^^ r) &&& 0x80 != 0 then ps ||| PSFlags.overflow else ps
    let ps := if result > 0xFF then ps ||| PSFlags.carry else ps
    { c with a := r, ps := zn ps r }

def cmp (reg value : UInt8) : Prog Unit :=
  modRegs fun c =>
    let ps := c.ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero)
    let ps := if reg >= value then ps ||| PSFlags.carry else ps
    let ps := if reg == value then ps ||| PSFlags.zero else ps
    let ps := if (reg - value) &&& 0x80 == 0x80 then ps ||| PSFlags.negative else ps
    { c with ps := ps }

/-- The four shifts: the new carry and the result. -/
inductive Shift where
  | asl | lsr | rol | ror

def shift (kind : Shift) (value : UInt8) : Prog UInt8 := do
  let c ← getRegs
  let carryIn := c.ps &&& PSFlags.carry != 0
  let (carryOut, result) : Bool × UInt8 :=
    match kind with
    | .asl => (value &&& 0x80 != 0, value <<< 1)
    | .lsr => (value &&& 0x01 != 0, value >>> 1)
    | .rol => (value &&& 0x80 != 0, (value <<< 1) ||| (if carryIn then 0x01 else 0x00))
    | .ror => (value &&& 0x01 != 0, (value >>> 1) ||| (if carryIn then 0x80 else 0x00))
  let ps := c.ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero)
  let ps := if carryOut then ps ||| PSFlags.carry else ps
  modRegs fun c => { c with ps := zn ps result }
  return result

/-- Read, dummy write, write: shift a memory operand. -/
def shiftAddr (kind : Shift) (addr : UInt16) : Prog Unit := do
  let value ← busRead addr
  busWrite addr value
  busWrite addr (← shift kind value)

def shiftAcc (kind : Shift) : Prog Unit := do
  setA (← shift kind (← getRegs).a)

def branchRelative (branch : Bool) (operand : UInt16) : Prog Unit := do
  if branch then
    -- a taken branch that does not cross a page ignores an IRQ that arrives on its last cycle
    quirk .branch
    dummyRead
    let pc := (← getRegs).pc
    let offset : UInt16 := if operand &&& 0x80 != 0 then operand ||| 0xFF00 else operand
    let target := pc + offset
    if target &&& 0xFF00 != pc &&& 0xFF00 then
      dummyRead
    setPC target

/-- `IRQ`: the 7-cycle interrupt sequence. An NMI that arrives in time takes over the
vector. -/
def irq : Prog Unit := do
  dummyRead
  dummyRead
  pushWord (← getRegs).pc
  let c ← getRegs
  push (c.ps ||| PSFlags.reserved)
  setFlags PSFlags.interrupt
  if ← takeNmi then
    setPC (← memoryReadWord nmiVector)
  else
    setPC (← memoryReadWord irqVector)

def brk : Prog Unit := do
  pushWord ((← getRegs).pc + 1)
  let c ← getRegs
  push (c.ps ||| PSFlags.brk ||| PSFlags.reserved)
  setFlags PSFlags.interrupt
  if ← takeNmi then
    setPC (← memoryReadWord nmiVector)
  else
    setPC (← memoryReadWord irqVector)
  -- the first instruction of the handler runs before any NMI
  quirk .afterBrk

/-- `SyaSxaAxa`: the unstable store opcodes SHY, SHX, SHA and TAS. -/
def syaSxaAxa (baseAddr : UInt16) (indexReg valueReg : UInt8) : Prog Unit := do
  let crossed := pageCrossed baseAddr indexReg
  let cyc ← cycles
  discard <| busRead (baseAddr + indexReg.toUInt16 - (if crossed then 0x100 else 0))
  -- a DMA in front of the dummy read changes the value written
  let hadDma := (← cycles) - cyc > 1
  let operand := baseAddr + indexReg.toUInt16
  let addrHigh := (operand >>> 8).toUInt8
  let addrLow := operand.toUInt8
  let addrHigh := if crossed then addrHigh &&& valueReg else addrHigh
  let value := if hadDma then valueReg else valueReg &&& ((baseAddr >>> 8).toUInt8 + 1)
  busWrite ((addrHigh.toUInt16 <<< 8) ||| addrLow.toUInt16) value

/-- Run the instruction body. `operand` is what `fetchOperand` returned. -/
def execOp (op : Op) (mode : AddrMode) (operand : UInt16) : Prog Unit := do
  match op with
  | .and => setA ((← getRegs).a &&& (← getOperandValue mode operand))
  | .eor => setA ((← getRegs).a ^^^ (← getOperandValue mode operand))
  | .ora => setA ((← getRegs).a ||| (← getOperandValue mode operand))
  | .adc => add (← getOperandValue mode operand)
  | .sbc => add ((← getOperandValue mode operand) ^^^ 0xFF)
  | .cpa => do let v ← getOperandValue mode operand; cmp (← getRegs).a v
  | .cpx => do let v ← getOperandValue mode operand; cmp (← getRegs).x v
  | .cpy => do let v ← getOperandValue mode operand; cmp (← getRegs).y v
  | .inc =>
    clearFlags (PSFlags.negative ||| PSFlags.zero)
    let value ← busRead operand
    busWrite operand value
    let value := value + 1
    modRegs fun c => { c with ps := zn c.ps value }
    busWrite operand value
  | .dec =>
    clearFlags (PSFlags.negative ||| PSFlags.zero)
    let value ← busRead operand
    busWrite operand value
    let value := value - 1
    modRegs fun c => { c with ps := zn c.ps value }
    busWrite operand value
  | .aslAcc => shiftAcc .asl
  | .aslMemory => shiftAddr .asl operand
  | .lsrAcc => shiftAcc .lsr
  | .lsrMemory => shiftAddr .lsr operand
  | .rolAcc => shiftAcc .rol
  | .rolMemory => shiftAddr .rol operand
  | .rorAcc => shiftAcc .ror
  | .rorMemory => shiftAddr .ror operand
  | .jmpAbs => setPC operand
  | .jmpInd =>
    -- the pointer's high byte is fetched without carrying into the next page
    if operand &&& 0xFF == 0xFF then
      let lo ← busRead operand
      let hi ← busRead (operand - 0xFF)
      setPC (lo.toUInt16 ||| (hi.toUInt16 <<< 8))
    else
      setPC (← memoryReadWord operand)
  | .jsr =>
    let lo ← readByte
    dummyRead
    pushWord (← getRegs).pc
    let hi ← readByte
    setPC ((hi.toUInt16 <<< 8) ||| lo.toUInt16)
  | .rts =>
    dummyRead
    let addr ← popWord
    dummyRead
    setPC (addr + 1)
  | .rti =>
    dummyRead
    setPS (← pop)
    setPC (← popWord)
  | .brk => brk
  | .bcc => branchRelative (!(← checkFlag PSFlags.carry)) operand
  | .bcs => branchRelative (← checkFlag PSFlags.carry) operand
  | .beq => branchRelative (← checkFlag PSFlags.zero) operand
  | .bmi => branchRelative (← checkFlag PSFlags.negative) operand
  | .bne => branchRelative (!(← checkFlag PSFlags.zero)) operand
  | .bpl => branchRelative (!(← checkFlag PSFlags.negative)) operand
  | .bvc => branchRelative (!(← checkFlag PSFlags.overflow)) operand
  | .bvs => branchRelative (← checkFlag PSFlags.overflow) operand
  | .bit =>
    let value ← getOperandValue mode operand
    modRegs fun c =>
      let ps := c.ps &&& ~~~(PSFlags.zero ||| PSFlags.overflow ||| PSFlags.negative)
      let ps := if c.a &&& value == 0 then ps ||| PSFlags.zero else ps
      let ps := if value &&& 0x40 != 0 then ps ||| PSFlags.overflow else ps
      let ps := if value &&& 0x80 != 0 then ps ||| PSFlags.negative else ps
      { c with ps := ps }
  | .lda => setA (← getOperandValue mode operand)
  | .ldx => setX (← getOperandValue mode operand)
  | .ldy => setY (← getOperandValue mode operand)
  | .sta => busWrite operand (← getRegs).a
  | .stx => busWrite operand (← getRegs).x
  | .sty => busWrite operand (← getRegs).y
  | .tax => setX (← getRegs).a
  | .tay => setY (← getRegs).a
  | .tsx => setX (← getRegs).sp
  | .txa => setA (← getRegs).x
  | .txs => setSP (← getRegs).x
  | .tya => setA (← getRegs).y
  | .pha => push (← getRegs).a
  | .php => push ((← getRegs).ps ||| PSFlags.brk ||| PSFlags.reserved)
  | .pla => do dummyRead; setA (← pop)
  | .plp => do dummyRead; setPS (← pop)
  | .inx => setX ((← getRegs).x + 1)
  | .iny => setY ((← getRegs).y + 1)
  | .dex => setX ((← getRegs).x - 1)
  | .dey => setY ((← getRegs).y - 1)
  | .clc => clearFlags PSFlags.carry
  | .cld => clearFlags PSFlags.decimal
  | .cli => clearFlags PSFlags.interrupt
  | .clv => clearFlags PSFlags.overflow
  | .sec => setFlags PSFlags.carry
  | .sed => setFlags PSFlags.decimal
  | .sei => setFlags PSFlags.interrupt
  | .nop => discard <| getOperandValue mode operand
  -- unofficial opcodes
  | .slo =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let shifted ← shift .asl value
    setA ((← getRegs).a ||| shifted)
    busWrite operand shifted
  | .sre =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let shifted ← shift .lsr value
    setA ((← getRegs).a ^^^ shifted)
    busWrite operand shifted
  | .rla =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let shifted ← shift .rol value
    setA ((← getRegs).a &&& shifted)
    busWrite operand shifted
  | .rra =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let shifted ← shift .ror value
    add shifted
    busWrite operand shifted
  | .sax => do let c ← getRegs; busWrite operand (c.a &&& c.x)
  | .lax =>
    let value ← getOperandValue mode operand
    setX value
    setA value
  | .dcp =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let value := value - 1
    cmp (← getRegs).a value
    busWrite operand value
  | .isb =>
    let value ← getOperandValue mode operand
    busWrite operand value
    let value := value + 1
    add (value ^^^ 0xFF)
    busWrite operand value
  | .aac =>
    setA ((← getRegs).a &&& (← getOperandValue mode operand))
    clearFlags PSFlags.carry
    if ← checkFlag PSFlags.negative then setFlags PSFlags.carry
  | .asr =>
    clearFlags PSFlags.carry
    setA ((← getRegs).a &&& (← getOperandValue mode operand))
    if (← getRegs).a &&& 0x01 != 0 then setFlags PSFlags.carry
    setA ((← getRegs).a >>> 1)
  | .arr =>
    let value ← getOperandValue mode operand
    let carry ← checkFlag PSFlags.carry
    setA ((((← getRegs).a &&& value) >>> 1) ||| (if carry then 0x80 else 0x00))
    clearFlags (PSFlags.carry ||| PSFlags.overflow)
    let a := (← getRegs).a
    if a &&& 0x40 != 0 then setFlags PSFlags.carry
    if ((if a &&& 0x40 != 0 then 0x01 else 0x00) ^^^ ((a >>> 5) &&& 0x01)) != 0 then
      setFlags PSFlags.overflow
  | .atx =>
    let value ← getOperandValue mode operand
    setA value
    setX value
    setA value
  | .axs =>
    let opValue ← getOperandValue mode operand
    let c ← getRegs
    let ax := c.a &&& c.x
    clearFlags PSFlags.carry
    if ax >= opValue then setFlags PSFlags.carry
    setX (ax - opValue)
  | .shy => do let base ← readWord; let c ← getRegs; syaSxaAxa base c.x c.y
  | .shx => do let base ← readWord; let c ← getRegs; syaSxaAxa base c.y c.x
  | .shaa => do let base ← readWord; let c ← getRegs; syaSxaAxa base c.y (c.x &&& c.a)
  | .shaz =>
    let base ← readZeroPagePointer (← readByte)
    let c ← getRegs
    syaSxaAxa base c.y (c.x &&& c.a)
  | .tas =>
    let base ← readWord
    let c ← getRegs
    syaSxaAxa base c.y (c.x &&& c.a)
    let c ← getRegs
    setSP (c.x &&& c.a)
  | .ane =>
    let imm ← getOperandValue mode operand
    let c ← getRegs
    setA ((c.a ||| 0xEE) &&& c.x &&& imm)
  | .las =>
    let value ← getOperandValue mode operand
    let v := value &&& (← getRegs).sp
    setA v
    setX v
    setSP v
  | .hlt =>
    -- the CPU is jammed: the same opcode is executed again, and no interrupt gets in
    modRegs fun c => { c with pc := c.pc - 1 }
    quirk .jam

/-! ## Running a program on the console -/

/-- Is an NMI due? If so, it is taken. -/
def pollNmi : M Bool := do
  let nmi := (← getCpu).needNmi
  if nmi then modCpu fun c => { c with needNmi := false }
  return nmi

/-- Run a program on the whole console: every bus access is a full CPU cycle. -/
def _root_.NES.Prog.run {α} : Prog α → CM α
  | .done a => pure a
  | .getRegs k => do (k (← get).regs).run
  | .setRegs r k => do
    modify fun s => match s with
      | ⟨hw, _, bus, ram, held⟩ => ⟨hw, r, bus, ram, held⟩
    (k ()).run
  | .read addr k => do (k (← memoryRead addr)).run
  | .write addr v k => do memoryWrite addr v; (k ()).run
  | .cycle k => do (k (← liftHw getCpu).cycleCount).run
  | .takeNmi k => do (k (← liftHw pollNmi)).run
  | .quirk q k => do
    match q with
    | .branch => liftHw (modCpu fun c => if c.runIrq && !c.prevRunIrq then { c with runIrq := false } else c)
    | .afterBrk => liftHw (modCpu fun c => { c with prevNeedNmi := false })
    | .jam => liftHw (modCpu fun c => { c with prevRunIrq := false, prevNeedNmi := false })
    (k ()).run

/-- One instruction, as a program. -/
def instr : Prog Unit := do
  let opCode ← getOpCode
  let mode := addrModeTable[opCode.toNat]!
  let operand ← fetchOperand mode
  execOp opTable[opCode.toNat]! mode operand

/-- Is an interrupt sequence due after the instruction that has just run? -/
def interruptDue : M Bool := do
  let c ← getCpu
  return c.prevRunIrq || c.prevNeedNmi

/-- `NesCpu::Exec`: one instruction, followed by the interrupt sequence if one is due. -/
def exec : CM Unit := do
  instr.run
  if (← liftHw interruptDue) then
    irq.run

/-- `n` instructions in a row. -/
def execs : Nat → CM Unit
  | 0 => pure ()
  | n + 1 => do exec; execs n

/-- `NesCpu::Reset`. Mesen reads the reset vector directly and then lets eight cycles
pass with the PPU and APU running. -/
def reset (softReset : Bool) (ppuOffset cpuOffset : UInt8) : CM Unit := do
  modCpu fun c => { c with
    nmiFlag := false
    irqFlag := 0
    spriteDmaTransfer := false
    spriteDmaOffset := 0
    needHalt := false
    dmcDmaRunning := false
    abortDmcDma := false }
  let lo ← memRead resetVector
  let hi ← memRead (resetVector + 1)
  modify fun s => match s with
    | ⟨hw, r, bus, ram, held⟩ =>
      let r := { r with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }
      let r : Regs :=
        if softReset then { r with ps := r.ps ||| PSFlags.interrupt, sp := r.sp - 0x03 }
        else { r with a := 0, sp := 0xFD, x := 0, y := 0, ps := PSFlags.interrupt }
      ⟨hw, r, bus, ram, held⟩
  modCpu fun c =>
    let c := if softReset then c else { c with irqMask := 0xFF, runIrq := false }
    { c with
      -- Mesen sets the count to -1, for the first cycle to wrap round to 0
      cycleCount := 0
      cycleStarted := false
      masterClock := 12 + cpuOffset.toNat
      ppuOffset := ppuOffset }
  for _ in [0:8] do
    startCpuCycle true
    endCpuCycle true

end Cpu

end NES
