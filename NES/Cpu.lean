import NES.OpTable
import NES.Ppu
import NES.Apu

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
def padRead (pad : Controller) : MByte × Controller :=
  let pad := if pad.strobe then { pad with stateBuffer := pad.pressed } else pad
  (pad.stateBuffer.and (.ofByte 0x01),
   { pad with stateBuffer := (pad.stateBuffer.shr ⟨true, false⟩).1 })

/-- `BaseControlDevice::StrobeProcessWrite`: the pad latches its buttons when the strobe
falls. -/
def padStrobe (value : UInt8) (pad : Controller) : Controller :=
  let strobe := value &&& 0x01 == 0x01
  if pad.strobe && !strobe then { pad with strobe := strobe, stateBuffer := pad.pressed }
  else { pad with strobe := strobe }

/-- `NesControlManager::ReadRam`: a CPU read of $4016 or $4017. The top three bits are
not driven and keep the open bus value. -/
def readRam (addr : UInt16) : M MByte :=
  modifyGet fun s =>
    let c := s.ctl
    let base := s.mem.openBus.and (.ofByte 0xE0)
    if addr == 0x4016 then
      let (v, pad) := padRead c.pad1
      (base.or v, { s with ctl := { c with pad1 := pad, wasInputRead := true } })
    else
      let (v, pad) := padRead c.pad2
      (base.or v, { s with ctl := { c with pad2 := pad, wasInputRead := true } })

/-- `NesControlManager::WriteRam`: a CPU write to $4016. The OUT pins only change at the
start of a "put" cycle, one or two CPU cycles later. -/
def writeRam (addr : UInt16) (value : UInt8) : M Unit := do
  let odd := (← getCpu).cycleCount &&& 0x01 != 0
  modCtl fun c => { c with writeAddr := addr, writeValue := value, writePending := if odd then 1 else 2 }

/-- `NesControlManager::ProcessWrites`. -/
def processWrites : M Unit :=
  modCtl fun c =>
    if c.writePending > 0 then
      let c := { c with writePending := c.writePending - 1 }
      if c.writePending == 0 then
        { c with pad1 := padStrobe c.writeValue c.pad1, pad2 := padStrobe c.writeValue c.pad2 }
      else c
    else c

end ControlManager

/-! ## The CPU bus -/

/-- `NesMemoryManager::Read`: dispatch a read to whatever answers at `addr`, and latch the
value on the open bus. A read of $4015 does not reach the external bus. Only console RAM
and the controller ports can answer with bits that are not known. -/
def memRead (addr : UInt16) : M MByte := do
  let value : MByte ←
    if addr < 0x2000 then
      pure ((fun (s : Console) =>
        let i := (addr &&& 0x07FF).toNat
        (⟨s.mem.internalRam[i]!, s.mem.ramUnk[i]!⟩ : MByte)) (← get))
    else if addr < 0x4000 then MByte.ofByte <$> Ppu.readRam addr
    else if addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A) then MByte.ofByte <$> Apu.readRam addr
    else if addr == 0x4016 || addr == 0x4017 then ControlManager.readRam addr
    else if addr >= 0x4020 then
      if addr >= 0x8000 then pure (.ofByte ((fun (s : Console) => s.cart.readRam addr 0) (← get)))
      else do
        let ob ← getOpenBus
        pure (.ofByte ((fun (s : Console) => s.cart.readRam addr ob) (← get)))
    else getOpenBusM
  if addr != 0x4015 then
    modMem fun m => { m with openBus := value }
  return value

/-- `NesMemoryManager::Write`. Console RAM keeps unknown bits as they are; everything
else needs to know what it is being sent. -/
def memWrite (addr : UInt16) (value : MByte) : M Unit := do
  if addr < 0x2000 then
    modMem fun m =>
      let i := (addr &&& 0x07FF).toNat
      { m with internalRam := m.internalRam.set! i value.val, ramUnk := m.ramUnk.set! i value.unk }
  else if addr < 0x4000 || addr == 0x4014 then Ppu.writeRam addr (← known value "write to the PPU")
  else if addr < 0x4014 || addr == 0x4015 || addr == 0x4017 then
    Apu.writeRam addr (← known value "write to the APU")
  else if addr == 0x4016 then ControlManager.writeRam addr (← known value "write to $4016")
  else if addr >= 0x4020 then
    let v ← known value "write to the cartridge"
    modCart fun c => c.writeRam addr v
  modMem fun m => { m with openBus := value }

namespace Cpu

def nmiVector : UInt16 := 0xFFFA
def resetVector : UInt16 := 0xFFFC
def irqVector : UInt16 := 0xFFFE

/-! ## Cycles -/

/-- `StartCpuCycle`: the first half of a CPU cycle. On NTSC a cycle is 12 master clocks;
a read samples the bus one master clock later than a write drives it. -/
def startCpuCycle (forRead : Bool) : M Unit := do
  modCpu fun c => { c with
    masterClock := c.masterClock + (if forRead then 5 else 7)
    cycleCount := c.cycleCount + 1 }
  Ppu.run ((fun (c : Cpu) => c.masterClock - c.ppuOffset.toUInt64) (← getCpu))
  -- `NesConsole::ProcessCpuClock`
  Apu.exec
  if (← get).ctl.writePending > 0 then
    ControlManager.processWrites

/-- `EndCpuCycle`: the second half of a CPU cycle, where the interrupt lines are sampled. -/
def endCpuCycle (forRead : Bool) : M Unit := do
  modCpu fun c => { c with masterClock := c.masterClock + (if forRead then 7 else 5) }
  Ppu.run ((fun (c : Cpu) => c.masterClock - c.ppuOffset.toUInt64) (← getCpu))
  if (← getCpu).ps.unk &&& PSFlags.interrupt != 0 then stick "interrupt disable flag"
  modCpu fun c =>
    { c with
      -- the internal NMI signal goes high the cycle after the edge is seen
      prevNeedNmi := c.needNmi
      needNmi := c.needNmi || (!c.prevNmiFlag && c.nmiFlag)
      prevNmiFlag := c.nmiFlag
      -- the IRQ line as it was at the end of the second-to-last cycle is what counts
      prevRunIrq := c.runIrq
      runIrq := (c.irqFlag &&& c.irqMask) > 0 && c.ps.val &&& PSFlags.interrupt == 0 }

/-- `ProcessDmaRead`: one DMA read. If the CPU was halted while reading $4000-$401F, the
DMA also reads the CPU's internal registers ($4015-$4017), with their side effects. -/
def processDmaRead (addr prevReadAddress : UInt16) (enableInternalRegReads : Bool) : M (MByte × UInt16) := do
  if !enableInternalRegReads then
    let val ← if addr >= 0x4000 && addr <= 0x401F then getOpenBusM else memRead addr
    return (val, addr)
  else
    let internalAddr := 0x4000 ||| (addr &&& 0x1F)
    let isSameAddress := internalAddr == addr
    let mut val : MByte := {}
    if internalAddr == 0x4015 then
      val ← memRead internalAddr
      if !isSameAddress then
        discard <| memRead addr
    else if internalAddr == 0x4016 || internalAddr == 0x4017 then
      if prevReadAddress == internalAddr then
        -- the pad does not see a second read of the same register in a row
        val ← getOpenBusM
      else
        val ← memRead internalAddr
      if !isSameAddress then
        -- bus conflict between the pad and the byte the DMA reads
        let obMask : MByte := .ofByte 0xE0
        let externalValue ← memRead addr
        val := (externalValue.and obMask).or ((val.and obMask.not).and (externalValue.and obMask.not))
    else
      val ← memRead addr
    return (val, internalAddr)

/-- The first lines of every DMA cycle: one more of the DMC's halt and alignment cycles
is used up. -/
def dmaProcessCycle : M Unit := do
  modCpu fun c =>
    if c.abortDmcDma then
      { c with dmcDmaRunning := false, abortDmcDma := false, needDummyRead := false, needHalt := false }
    else if c.needHalt then { c with needHalt := false }
    else if c.needDummyRead then { c with needDummyRead := false }
    else c
  startCpuCycle true

/-- The `while` loop of `ProcessPendingDma`. -/
def dmaLoop (readAddress : UInt16) (enableInternalRegReads skipDummyReads : Bool) :
    Nat → UInt16 → UInt16 → UInt8 → MByte → M Unit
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
          DeltaModulationChannel.setDmcReadBuffer (← known v "DMC sample")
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

/-- `ProcessPendingDma`: before a read, run any DMA that has been requested. The CPU is
halted on the read of `readAddress`, which is repeated on the idle cycles. -/
def processPendingDma (readAddress : UInt16) : M Unit := do
  let c ← getCpu
  if !c.needHalt then
    return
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
  dmaLoop readAddress enableInternalRegReads skipDummyReads 2048 readAddress 0 0 {}

/-- `NesCpu::MemoryRead`: one read cycle. -/
def memoryRead (addr : UInt16) : M MByte := do
  processPendingDma addr
  startCpuCycle true
  let value ← memRead addr
  endCpuCycle true
  return value

/-- `NesCpu::MemoryWrite`: one write cycle. -/
def memoryWrite (addr : UInt16) (value : MByte) : M Unit := do
  startCpuCycle false
  memWrite addr value
  endCpuCycle false

/-! ## Registers and flags

A, X, Y and the status flags may hold bits that are not known. The stack pointer and the
program counter are always known, and so is every address. -/

@[inline] def setFlags (flags : UInt8) : M Unit :=
  modCpu fun c => { c with ps := c.ps.or (.ofByte flags) }
@[inline] def clearFlags (flags : UInt8) : M Unit :=
  modCpu fun c => { c with ps := c.ps.and (.ofByte (~~~flags)) }
/-- One status flag, which may be unknown. -/
@[inline] def flag (f : UInt8) : M MBit := return (← getCpu).ps.test f
/-- Set one status flag from a bit that may be unknown. -/
@[inline] def putFlag (f : UInt8) (b : MBit) : M Unit :=
  modCpu fun c => { c with ps := c.ps.setBit f b }

/-- Set Z and N from `value` (`SetZeroNegativeFlags` after clearing them). -/
@[inline] def zn (ps value : MByte) : MByte :=
  (ps.setBit PSFlags.zero value.isZero).setBit PSFlags.negative (value.bit 7)

@[inline] def setA (value : MByte) : M Unit := modCpu fun c => { c with a := value, ps := zn c.ps value }
@[inline] def setX (value : MByte) : M Unit := modCpu fun c => { c with x := value, ps := zn c.ps value }
@[inline] def setY (value : MByte) : M Unit := modCpu fun c => { c with y := value, ps := zn c.ps value }
@[inline] def setSP (value : UInt8) : M Unit := modCpu fun c => { c with sp := value }
@[inline] def setPC (value : UInt16) : M Unit := modCpu fun c => { c with pc := value }
/-- `SetPS`: the B and unused bits are not stored. -/
@[inline] def setPS (value : MByte) : M Unit := modCpu fun c => { c with ps := value.and (.ofByte 0xCF) }

/-- The X register, where the model needs to know it (as an index). -/
@[inline] def knownX : M UInt8 := do known (← getCpu).x "X as an index"
@[inline] def knownY : M UInt8 := do known (← getCpu).y "Y as an index"

/-! ## Fetching

Code and addresses must be known: an opcode, an operand byte or a pointer with unknown
bits stops the run. -/

/-- One read cycle whose result must be known. -/
def memoryReadK (addr : UInt16) (what : String) : M UInt8 := do
  known (← memoryRead addr) what

def getOpCode : M UInt8 := do
  let v ← memoryReadK (← getCpu).pc "opcode"
  modCpu fun c => { c with pc := c.pc + 1 }
  return v

def dummyRead : M Unit := do
  discard <| memoryRead (← getCpu).pc

def readByte : M UInt8 := do
  let v ← memoryReadK (← getCpu).pc "operand byte"
  modCpu fun c => { c with pc := c.pc + 1 }
  return v

def readWord : M UInt16 := do
  let lo ← readByte
  let hi ← readByte
  return (hi.toUInt16 <<< 8) ||| lo.toUInt16

def memoryReadWord (addr : UInt16) : M UInt16 := do
  let lo ← memoryReadK addr "pointer"
  let hi ← memoryReadK (addr + 1) "pointer"
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

def push (value : MByte) : M Unit := do
  memoryWrite ((← getCpu).sp.toUInt16 + 0x100) value
  modCpu fun c => { c with sp := c.sp - 1 }

def pushWord (value : UInt16) : M Unit := do
  push (.ofByte (value >>> 8).toUInt8)
  push (.ofByte value.toUInt8)

def pop : M MByte := do
  modCpu fun c => { c with sp := c.sp + 1 }
  memoryRead (0x100 + (← getCpu).sp.toUInt16)

def popWord : M UInt16 := do
  let lo ← known (← pop) "return address"
  let hi ← known (← pop) "return address"
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- Read a zero page pointer; it wraps inside the zero page. -/
def readZeroPagePointer (zero : UInt8) : M UInt16 := do
  if zero == 0xFF then
    let lo ← memoryReadK 0xFF "pointer"
    let hi ← memoryReadK 0x00 "pointer"
    return lo.toUInt16 ||| (hi.toUInt16 <<< 8)
  else memoryReadWord zero.toUInt16

@[inline] def pageCrossed (base : UInt16) (index : UInt8) : Bool :=
  (base + index.toUInt16) &&& 0xFF00 != base &&& 0xFF00

/-- `GetAbsXAddr` / `GetAbsYAddr` / the tail of `GetIndYAddr`: add the index. The 6502
reads from the address before the carry into the high byte: always for instructions that
write (`dummyRead`), and only when a page is crossed for instructions that read. -/
def indexedAddr (baseAddr : UInt16) (index : UInt8) (dummyRead : Bool) : M UInt16 := do
  let crossed := pageCrossed baseAddr index
  if crossed || dummyRead then
    discard <| memoryRead (baseAddr + index.toUInt16 - (if crossed then 0x100 else 0))
  return baseAddr + index.toUInt16

/-- `FetchOperand`: read the operand bytes and work out the effective address. -/
def fetchOperand (mode : AddrMode) : M UInt16 := do
  match mode with
  | .acc | .imp => dummyRead; return 0
  | .imm | .rel => return (← readByte).toUInt16
  | .zero => return (← readByte).toUInt16
  | .zeroX =>
    let value ← readByte
    discard <| memoryRead value.toUInt16
    return (value + (← knownX)).toUInt16
  | .zeroY =>
    let value ← readByte
    discard <| memoryRead value.toUInt16
    return (value + (← knownY)).toUInt16
  | .ind => readWord
  | .indX =>
    let zero ← readByte
    discard <| memoryRead zero.toUInt16
    readZeroPagePointer (zero + (← knownX))
  | .indY =>
    let addr ← readZeroPagePointer (← readByte)
    indexedAddr addr (← knownY) false
  | .indYW =>
    let addr ← readZeroPagePointer (← readByte)
    indexedAddr addr (← knownY) true
  | .abs => readWord
  | .absX => do let base ← readWord; indexedAddr base (← knownX) false
  | .absXW => do let base ← readWord; indexedAddr base (← knownX) true
  | .absY => do let base ← readWord; indexedAddr base (← knownY) false
  | .absYW => do let base ← readWord; indexedAddr base (← knownY) true
  | .other | .none => return 0

/-- `GetOperandValue`. -/
def getOperandValue (mode : AddrMode) (operand : UInt16) : M MByte :=
  if mode.isMem then memoryRead operand else pure (.ofByte operand.toUInt8)

/-- The operand, for the instructions that are only modelled on known values. -/
def getOperandValueK (mode : AddrMode) (operand : UInt16) : M UInt8 := do
  known (← getOperandValue mode operand) "operand of an unofficial opcode"

/-! ## Instructions -/

/-- `ADD`: binary add with carry. The 2A03 has no decimal mode. -/
def add (value : MByte) : M Unit :=
  modCpu fun c =>
    let (r, carry) := c.a.adc value (c.ps.test PSFlags.carry)
    -- overflow: the operands agree in sign and the result does not
    let v := (((c.a.xor value).not).and (c.a.xor r)).bit 7
    let ps := (c.ps.setBit PSFlags.carry carry).setBit PSFlags.overflow v
    { c with a := r, ps := zn ps r }

def cmp (reg value : MByte) : M Unit :=
  modCpu fun c =>
    let (r, carry) := reg.sub value
    { c with ps := zn (c.ps.setBit PSFlags.carry carry) r }

/-- The four shifts: the new carry and the result. -/
inductive Shift where
  | asl | lsr | rol | ror

def shift (kind : Shift) (value : MByte) : M MByte :=
  modifyGet fun s =>
    let c := s.cpu
    let carryIn := c.ps.test PSFlags.carry
    let (result, carryOut) : MByte × MBit :=
      match kind with
      | .asl => value.shl ⟨false, false⟩
      | .lsr => value.shr ⟨false, false⟩
      | .rol => value.shl carryIn
      | .ror => value.shr carryIn
    (result, { s with cpu := { c with ps := zn (c.ps.setBit PSFlags.carry carryOut) result } })

/-- Read, dummy write, write: shift a memory operand. -/
def shiftAddr (kind : Shift) (addr : UInt16) : M Unit := do
  let value ← memoryRead addr
  memoryWrite addr value
  memoryWrite addr (← shift kind value)

def shiftAcc (kind : Shift) : M Unit := do
  setA (← shift kind (← getCpu).a)

def branchRelative (branch : Bool) (operand : UInt16) : M Unit := do
  if branch then
    -- a taken branch that does not cross a page ignores an IRQ that arrives on its last cycle
    modCpu fun c => if c.runIrq && !c.prevRunIrq then { c with runIrq := false } else c
    dummyRead
    let pc := (← getCpu).pc
    let offset : UInt16 := if operand &&& 0x80 != 0 then operand ||| 0xFF00 else operand
    let target := pc + offset
    if target &&& 0xFF00 != pc &&& 0xFF00 then
      dummyRead
    setPC target

/-- Branch if flag `f` equals `want`. A flag that is not known is a decision. -/
def branchOn (f : UInt8) (want : Bool) (operand : UInt16) : M Unit := do
  let b ← decideBit (← flag f) "branch on an unknown flag"
  branchRelative (b == want) operand

/-- `IRQ`: the 7-cycle interrupt sequence. An NMI that arrives in time takes over the
vector. -/
def irq : M Unit := do
  dummyRead
  dummyRead
  pushWord (← getCpu).pc
  let c ← getCpu
  push (c.ps.or (.ofByte PSFlags.reserved))
  setFlags PSFlags.interrupt
  if c.needNmi then
    modCpu fun c => { c with needNmi := false }
    setPC (← memoryReadWord nmiVector)
  else
    setPC (← memoryReadWord irqVector)

def brk : M Unit := do
  pushWord ((← getCpu).pc + 1)
  let c ← getCpu
  push (c.ps.or (.ofByte (PSFlags.brk ||| PSFlags.reserved)))
  setFlags PSFlags.interrupt
  if c.needNmi then
    modCpu fun c => { c with needNmi := false }
    setPC (← memoryReadWord nmiVector)
  else
    setPC (← memoryReadWord irqVector)
  -- the first instruction of the handler runs before any NMI
  modCpu fun c => { c with prevNeedNmi := false }

/-- `SyaSxaAxa`: the unstable store opcodes SHY, SHX, SHA and TAS. -/
def syaSxaAxa (baseAddr : UInt16) (indexReg valueReg : UInt8) : M Unit := do
  let crossed := pageCrossed baseAddr indexReg
  let cyc := (← getCpu).cycleCount
  discard <| memoryRead (baseAddr + indexReg.toUInt16 - (if crossed then 0x100 else 0))
  -- a DMA in front of the dummy read changes the value written
  let hadDma := (← getCpu).cycleCount - cyc > 1
  let operand := baseAddr + indexReg.toUInt16
  let addrHigh := (operand >>> 8).toUInt8
  let addrLow := operand.toUInt8
  let addrHigh := if crossed then addrHigh &&& valueReg else addrHigh
  let value := if hadDma then valueReg else valueReg &&& ((baseAddr >>> 8).toUInt8 + 1)
  memoryWrite ((addrHigh.toUInt16 <<< 8) ||| addrLow.toUInt16) (.ofByte value)

/-- A, X and Y, for the unofficial opcodes that are only modelled on known values. -/
def knownAXY : M (UInt8 × UInt8 × UInt8) := do
  let c ← getCpu
  return (← known c.a "A in an unofficial opcode", ← known c.x "X in an unofficial opcode",
    ← known c.y "Y in an unofficial opcode")

/-- Run the instruction body. `operand` is what `fetchOperand` returned. -/
def execOp (op : Op) (mode : AddrMode) (operand : UInt16) : M Unit := do
  match op with
  | .and => setA ((← getCpu).a.and (← getOperandValue mode operand))
  | .eor => setA ((← getCpu).a.xor (← getOperandValue mode operand))
  | .ora => setA ((← getCpu).a.or (← getOperandValue mode operand))
  | .adc => add (← getOperandValue mode operand)
  | .sbc => add (← getOperandValue mode operand).not
  | .cpa => do let v ← getOperandValue mode operand; cmp (← getCpu).a v
  | .cpx => do let v ← getOperandValue mode operand; cmp (← getCpu).x v
  | .cpy => do let v ← getOperandValue mode operand; cmp (← getCpu).y v
  | .inc =>
    let value ← memoryRead operand
    memoryWrite operand value
    let value := value.inc
    modCpu fun c => { c with ps := zn c.ps value }
    memoryWrite operand value
  | .dec =>
    let value ← memoryRead operand
    memoryWrite operand value
    let value := value.dec
    modCpu fun c => { c with ps := zn c.ps value }
    memoryWrite operand value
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
      let lo ← memoryReadK operand "pointer"
      let hi ← memoryReadK (operand - 0xFF) "pointer"
      setPC (lo.toUInt16 ||| (hi.toUInt16 <<< 8))
    else
      setPC (← memoryReadWord operand)
  | .jsr =>
    let lo ← readByte
    dummyRead
    pushWord (← getCpu).pc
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
  | .bcc => branchOn PSFlags.carry false operand
  | .bcs => branchOn PSFlags.carry true operand
  | .beq => branchOn PSFlags.zero true operand
  | .bmi => branchOn PSFlags.negative true operand
  | .bne => branchOn PSFlags.zero false operand
  | .bpl => branchOn PSFlags.negative false operand
  | .bvc => branchOn PSFlags.overflow false operand
  | .bvs => branchOn PSFlags.overflow true operand
  | .bit =>
    let value ← getOperandValue mode operand
    modCpu fun c =>
      let ps := c.ps.setBit PSFlags.zero (c.a.and value).isZero
      let ps := ps.setBit PSFlags.overflow (value.bit 6)
      let ps := ps.setBit PSFlags.negative (value.bit 7)
      { c with ps := ps }
  | .lda => setA (← getOperandValue mode operand)
  | .ldx => setX (← getOperandValue mode operand)
  | .ldy => setY (← getOperandValue mode operand)
  | .sta => memoryWrite operand (← getCpu).a
  | .stx => memoryWrite operand (← getCpu).x
  | .sty => memoryWrite operand (← getCpu).y
  | .tax => setX (← getCpu).a
  | .tay => setY (← getCpu).a
  | .tsx => setX (.ofByte (← getCpu).sp)
  | .txa => setA (← getCpu).x
  | .txs => setSP (← known (← getCpu).x "X into the stack pointer")
  | .tya => setA (← getCpu).y
  | .pha => push (← getCpu).a
  | .php => push ((← getCpu).ps.or (.ofByte (PSFlags.brk ||| PSFlags.reserved)))
  | .pla => do dummyRead; setA (← pop)
  | .plp => do dummyRead; setPS (← pop)
  | .inx => setX (← getCpu).x.inc
  | .iny => setY (← getCpu).y.inc
  | .dex => setX (← getCpu).x.dec
  | .dey => setY (← getCpu).y.dec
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
    memoryWrite operand value
    let shifted ← shift .asl value
    setA ((← getCpu).a.or shifted)
    memoryWrite operand shifted
  | .sre =>
    let value ← getOperandValue mode operand
    memoryWrite operand value
    let shifted ← shift .lsr value
    setA ((← getCpu).a.xor shifted)
    memoryWrite operand shifted
  | .rla =>
    let value ← getOperandValue mode operand
    memoryWrite operand value
    let shifted ← shift .rol value
    setA ((← getCpu).a.and shifted)
    memoryWrite operand shifted
  | .rra =>
    let value ← getOperandValue mode operand
    memoryWrite operand value
    let shifted ← shift .ror value
    add shifted
    memoryWrite operand shifted
  | .sax => do let c ← getCpu; memoryWrite operand (c.a.and c.x)
  | .lax =>
    let value ← getOperandValue mode operand
    setX value
    setA value
  | .dcp =>
    let value ← getOperandValue mode operand
    memoryWrite operand value
    let value := value.dec
    cmp (← getCpu).a value
    memoryWrite operand value
  | .isb =>
    let value ← getOperandValue mode operand
    memoryWrite operand value
    let value := value.inc
    add value.not
    memoryWrite operand value
  | .aac =>
    setA ((← getCpu).a.and (← getOperandValue mode operand))
    putFlag PSFlags.carry (← flag PSFlags.negative)
  | .asr =>
    let a := (← getCpu).a.and (← getOperandValue mode operand)
    let (r, carry) := a.shr ⟨false, false⟩
    putFlag PSFlags.carry carry
    setA r
  | .arr =>
    let value ← getOperandValueK mode operand
    let (a0, _, _) ← knownAXY
    let carry ← decideBit (← flag PSFlags.carry) "carry in ARR"
    let a := ((a0 &&& value) >>> 1) ||| (if carry then 0x80 else 0x00)
    setA (.ofByte a)
    clearFlags (PSFlags.carry ||| PSFlags.overflow)
    if a &&& 0x40 != 0 then setFlags PSFlags.carry
    if ((if a &&& 0x40 != 0 then 0x01 else 0x00) ^^^ ((a >>> 5) &&& 0x01)) != (0 : UInt8) then
      setFlags PSFlags.overflow
  | .atx =>
    let value ← getOperandValue mode operand
    setA value
    setX value
    setA value
  | .axs =>
    let opValue ← getOperandValue mode operand
    let c ← getCpu
    let (r, carry) := (c.a.and c.x).sub opValue
    putFlag PSFlags.carry carry
    setX r
  | .shy => do let base ← readWord; let (_, x, y) ← knownAXY; syaSxaAxa base x y
  | .shx => do let base ← readWord; let (_, x, y) ← knownAXY; syaSxaAxa base y x
  | .shaa => do let base ← readWord; let (a, x, y) ← knownAXY; syaSxaAxa base y (x &&& a)
  | .shaz =>
    let base ← readZeroPagePointer (← readByte)
    let (a, x, y) ← knownAXY
    syaSxaAxa base y (x &&& a)
  | .tas =>
    let base ← readWord
    let (a, x, y) ← knownAXY
    syaSxaAxa base y (x &&& a)
    setSP (x &&& a)
  | .ane =>
    let imm ← getOperandValue mode operand
    let c ← getCpu
    setA (((c.a.or (.ofByte 0xEE)).and c.x).and imm)
  | .las =>
    let value ← getOperandValueK mode operand
    let v := value &&& (← getCpu).sp
    setA (.ofByte v)
    setX (.ofByte v)
    setSP v
  | .hlt =>
    -- the CPU is jammed: the same opcode is executed again, and no interrupt gets in
    modCpu fun c => { c with pc := c.pc - 1, prevRunIrq := false, prevNeedNmi := false }

/-- `NesCpu::Exec`: one instruction, followed by the interrupt sequence if one is due. -/
def exec : M Unit := do
  let opCode ← getOpCode
  let mode := addrModeTable[opCode.toNat]!
  let operand ← fetchOperand mode
  execOp opTable[opCode.toNat]! mode operand
  let c ← getCpu
  if c.prevRunIrq || c.prevNeedNmi then
    irq

/-- `NesCpu::Reset`. Mesen reads the reset vector directly and then lets eight cycles
pass with the PPU and APU running. -/
def reset (softReset : Bool) (ppuOffset cpuOffset : UInt8) : M Unit := do
  modCpu fun c => { c with
    nmiFlag := false
    irqFlag := 0
    spriteDmaTransfer := false
    spriteDmaOffset := 0
    needHalt := false
    dmcDmaRunning := false
    abortDmcDma := false }
  let lo ← known (← memRead resetVector) "reset vector"
  let hi ← known (← memRead (resetVector + 1)) "reset vector"
  modCpu fun c =>
    let c := { c with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }
    let c :=
      if softReset then { c with ps := c.ps.or (.ofByte PSFlags.interrupt), sp := c.sp - 0x03 }
      else { c with irqMask := 0xFF, a := {}, sp := 0xFD, x := {}, y := {}, ps := .ofByte PSFlags.interrupt, runIrq := false }
    { c with
      cycleCount := 0xFFFFFFFFFFFFFFFF
      masterClock := 12 + cpuOffset.toUInt64
      ppuOffset := ppuOffset }
  repeatM 8 do
    startCpuCycle true
    endCpuCycle true

end Cpu

end NES
