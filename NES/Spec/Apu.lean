module

public import NES.Spec.State

@[expose] public section

/-!
# The APU (`Core/NES/APU`)

The five channels, the frame counter and the DMC's requests for DMA. The APU matters to
the rest of the console through its two interrupt sources, through the CPU cycles the
DMC steals, and through what a game reads back from $4015.

Mesen does not step the APU on every CPU cycle. `Apu.exec` counts the cycle, and the
channels are brought up to date (`Apu.run`) only when a register is touched or an
interrupt or DMA could be due. The port keeps that structure.

The audio samples themselves are not produced: each channel keeps the level it last
sent to the mixer (`ApuTimer.lastOutput`) and the mixer is left out.
-/

namespace NES

local macro_rules | `($x <<< $y) => `(binop% HShiftLeft.hShiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(binop% HShiftRight.hShiftRight $x $y)

namespace Apu
/-- `NesSoundMixer::CycleLength`: Mesen ends an audio frame after this many CPU cycles. -/
def cycleLength : UInt32 := 10000
end Apu

/-! ## Length counter, envelope, timer -/

namespace ApuLengthCounter

def lcLookupTable : Array UInt8 :=
  #[10, 254, 20, 2, 40, 4, 80, 6, 160, 8, 60, 10, 14, 12, 26, 14,
    12, 16, 24, 18, 48, 20, 96, 22, 192, 24, 72, 26, 16, 28, 32, 30]

/-- `InitializeLengthCounter`. The caller also sets the APU's `needToRun`. -/
def init (haltFlag : Bool) (l : ApuLengthCounter) : ApuLengthCounter :=
  { l with newHaltValue := haltFlag }

/-- `LoadLengthCounter`. The result says whether the APU's `needToRun` must be set. -/
def load (value : UInt8) (l : ApuLengthCounter) : ApuLengthCounter × Bool :=
  if l.enabled then
    ({ l with reloadValue := lcLookupTable[value.toNat]!, previousValue := l.counter }, true)
  else (l, false)

def reset (softReset : Bool) (l : ApuLengthCounter) : ApuLengthCounter :=
  if softReset && l.isTriangle then
    -- at reset the triangle's length counter is unaffected
    { l with enabled := false }
  else
    { isTriangle := l.isTriangle }

def reloadCounter (l : ApuLengthCounter) : ApuLengthCounter :=
  let l :=
    if l.reloadValue != 0 then
      { l with counter := if l.counter == l.previousValue then l.reloadValue else l.counter, reloadValue := 0 }
    else l
  { l with halt := l.newHaltValue }

def tick (l : ApuLengthCounter) : ApuLengthCounter :=
  if l.counter > 0 && !l.halt then { l with counter := l.counter - 1 } else l

def setEnabled (enabled : Bool) (l : ApuLengthCounter) : ApuLengthCounter :=
  { l with counter := if enabled then l.counter else 0, enabled := enabled }

end ApuLengthCounter

namespace ApuEnvelope

def init (regValue : UInt8) (e : ApuEnvelope) : ApuEnvelope :=
  { e with
    lengthCounter := e.lengthCounter.init (regValue &&& 0x20 != 0)
    constantVolume := regValue &&& 0x10 != 0
    volume := regValue &&& 0x0F }

def getVolume (e : ApuEnvelope) : UInt8 :=
  if e.lengthCounter.counter > 0 then (if e.constantVolume then e.volume else e.counter) else 0

def reset (softReset : Bool) (e : ApuEnvelope) : ApuEnvelope :=
  { lengthCounter := e.lengthCounter.reset softReset }

def tick (e : ApuEnvelope) : ApuEnvelope :=
  if !e.start then
    let divider := e.divider - 1
    if divider < 0 then
      { e with
        divider := e.volume.toInt8
        counter :=
          if e.counter > 0 then e.counter - 1
          else if e.lengthCounter.halt then 15 else e.counter }
    else { e with divider := divider }
  else
    { e with start := false, counter := 15, divider := e.volume.toInt8 }

end ApuEnvelope

namespace ApuTimer

/-- `ApuTimer::Run`: advance towards `targetCycle`; `true` when the timer expired on the
way (the channel then clocks its sequencer and calls again). -/
def run (targetCycle : UInt32) (t : ApuTimer) : Bool × ApuTimer :=
  let cyclesToRun : Int := (targetCycle.toNat : Int) - t.previousCycle.toNat
  if cyclesToRun > t.timer.toNat then
    (true, { t with previousCycle := t.previousCycle + t.timer.toUInt32 + 1, timer := t.period })
  else
    (false, { t with timer := t.timer - UInt16.ofNat cyclesToRun.toNat, previousCycle := targetCycle })

/-- Upper bound on how often `run` can report an expiry before reaching `targetCycle`. -/
def fuel (targetCycle : UInt32) (t : ApuTimer) : Nat := targetCycle.toNat - t.previousCycle.toNat + 1

def reset (_ : ApuTimer) : ApuTimer := {}

end ApuTimer

/-! ## Square channels -/

namespace SquareChannel

def dutySequences : Array UInt8 :=
  #[0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 0, 0]

def isMuted (q : SquareChannel) : Bool :=
  q.realPeriod < 8 || (!q.sweepNegate && q.sweepTargetPeriod > 0x7FF)

def updateTargetPeriod (q : SquareChannel) : SquareChannel :=
  let shiftResult := (q.realPeriod >>> q.sweepShift.toUInt16).toUInt32
  let period := q.realPeriod.toUInt32
  let target :=
    if q.sweepNegate then
      -- channel 1 subtracts one more (ones' complement)
      if q.isChannel1 then period - shiftResult - 1 else period - shiftResult
    else period + shiftResult
  { q with sweepTargetPeriod := target }

def setPeriod (newPeriod : UInt16) (q : SquareChannel) : SquareChannel :=
  updateTargetPeriod { q with realPeriod := newPeriod, timer := { q.timer with period := newPeriod * 2 + 1 } }

def updateOutput (q : SquareChannel) : SquareChannel :=
  let out :=
    if isMuted q then 0
    else dutySequences[q.duty.toNat * 8 + q.dutyPos.toNat]! * q.envelope.getVolume
  { q with timer := { q.timer with lastOutput := out } }

def runLoop (targetCycle : UInt32) : Nat → SquareChannel → SquareChannel
  | 0, q => q
  | fuel + 1, q =>
    let (expired, t) := q.timer.run targetCycle
    let q := { q with timer := t }
    if expired then
      runLoop targetCycle fuel (updateOutput { q with dutyPos := (q.dutyPos - 1) &&& 0x07 })
    else q

def run (targetCycle : UInt32) (q : SquareChannel) : SquareChannel :=
  runLoop targetCycle (q.timer.fuel targetCycle) q

def reset (softReset : Bool) (q : SquareChannel) : SquareChannel :=
  updateTargetPeriod { isChannel1 := q.isChannel1, envelope := q.envelope.reset softReset }

/-- A write to $4000-$4003 or $4004-$4007. The result says whether to set the APU's
`needToRun`. -/
def write (addr : UInt16) (value : UInt8) (q : SquareChannel) : SquareChannel × Bool :=
  let reg := addr &&& 0x03
  let (q, need) : SquareChannel × Bool :=
    if reg == 0 then
      ({ q with envelope := q.envelope.init value, duty := (value &&& 0xC0) >>> 6 }, true)
    else if reg == 1 then
      (updateTargetPeriod { q with
        sweepEnabled := value &&& 0x80 != 0
        sweepNegate := value &&& 0x08 != 0
        sweepPeriod := ((value &&& 0x70) >>> 4) + 1
        sweepShift := value &&& 0x07
        reloadSweep := true }, false)
    else if reg == 2 then
      (setPeriod ((q.realPeriod &&& 0x0700) ||| value.toUInt16) q, false)
    else
      let (lc, need) := q.envelope.lengthCounter.load (value >>> 3)
      let q := { q with envelope := { q.envelope with lengthCounter := lc } }
      let q := setPeriod ((q.realPeriod &&& 0xFF) ||| ((value &&& 0x07).toUInt16 <<< 8)) q
      -- the sequencer and the envelope restart
      ({ q with dutyPos := 0, envelope := { q.envelope with start := true } }, need)
  (updateOutput q, need)

def tickSweep (q : SquareChannel) : SquareChannel :=
  let q := { q with sweepDivider := q.sweepDivider - 1 }
  let q :=
    if q.sweepDivider == 0 then
      let q :=
        if q.sweepShift > 0 && q.sweepEnabled && q.realPeriod >= 8 && q.sweepTargetPeriod <= 0x7FF then
          setPeriod q.sweepTargetPeriod.toUInt16 q
        else q
      { q with sweepDivider := q.sweepPeriod }
    else q
  if q.reloadSweep then { q with sweepDivider := q.sweepPeriod, reloadSweep := false } else q

def tickEnvelope (q : SquareChannel) : SquareChannel := { q with envelope := q.envelope.tick }

def tickLengthCounter (q : SquareChannel) : SquareChannel :=
  { q with envelope := { q.envelope with lengthCounter := q.envelope.lengthCounter.tick } }

def reloadLengthCounter (q : SquareChannel) : SquareChannel :=
  { q with envelope := { q.envelope with lengthCounter := q.envelope.lengthCounter.reloadCounter } }

def setEnabled (enabled : Bool) (q : SquareChannel) : SquareChannel :=
  { q with envelope := { q.envelope with lengthCounter := q.envelope.lengthCounter.setEnabled enabled } }

end SquareChannel

/-! ## Triangle channel -/

namespace TriangleChannel

def sequence : Array UInt8 :=
  #[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def runLoop (targetCycle : UInt32) : Nat → TriangleChannel → TriangleChannel
  | 0, t => t
  | fuel + 1, t =>
    let (expired, timer) := t.timer.run targetCycle
    let t := { t with timer := timer }
    if expired then
      -- the sequencer runs while both the linear and the length counter are non-zero
      if t.lengthCounter.counter > 0 && t.linearCounter > 0 then
        let pos := (t.sequencePosition + 1) &&& 0x1F
        runLoop targetCycle fuel
          { t with sequencePosition := pos, timer := { t.timer with lastOutput := sequence[pos.toNat]! } }
      else runLoop targetCycle fuel t
    else t

def run (targetCycle : UInt32) (t : TriangleChannel) : TriangleChannel :=
  runLoop targetCycle (t.timer.fuel targetCycle) t

def reset (softReset : Bool) (t : TriangleChannel) : TriangleChannel :=
  { lengthCounter := t.lengthCounter.reset softReset }

/-- A write to $4008-$400B. -/
def write (addr : UInt16) (value : UInt8) (t : TriangleChannel) : TriangleChannel × Bool :=
  let reg := addr &&& 0x03
  if reg == 0 then
    let control := value &&& 0x80 != 0
    ({ t with
      linearControlFlag := control
      linearCounterReload := value &&& 0x7F
      lengthCounter := t.lengthCounter.init control }, true)
  else if reg == 2 then
    ({ t with timer := { t.timer with period := (t.timer.period &&& 0xFF00) ||| value.toUInt16 } }, false)
  else if reg == 3 then
    let (lc, need) := t.lengthCounter.load (value >>> 3)
    ({ t with
      lengthCounter := lc
      timer := { t.timer with period := (t.timer.period &&& 0xFF) ||| ((value &&& 0x07).toUInt16 <<< 8) }
      linearReloadFlag := true }, need)
  else (t, false)

def tickLinearCounter (t : TriangleChannel) : TriangleChannel :=
  let t :=
    if t.linearReloadFlag then { t with linearCounter := t.linearCounterReload }
    else if t.linearCounter > 0 then { t with linearCounter := t.linearCounter - 1 }
    else t
  if !t.linearControlFlag then { t with linearReloadFlag := false } else t

end TriangleChannel

/-! ## Noise channel -/

namespace NoiseChannel

def periodLookupTable : Array UInt16 :=
  #[4, 8, 16, 32, 64, 96, 128, 160, 202, 254, 380, 508, 762, 1016, 2034, 4068]

def runLoop (targetCycle : UInt32) : Nat → NoiseChannel → NoiseChannel
  | 0, n => n
  | fuel + 1, n =>
    let (expired, timer) := n.timer.run targetCycle
    let n := { n with timer := timer }
    if expired then
      -- feedback is bit 0 xor bit 6 (mode set) or bit 1
      let feedback := (n.shiftRegister &&& 0x01) ^^^ ((n.shiftRegister >>> (if n.modeFlag then 6 else 1)) &&& 0x01)
      let sr := (n.shiftRegister >>> 1) ||| (feedback <<< 14)
      let out := if sr &&& 0x01 == 0x01 then 0 else n.envelope.getVolume
      runLoop targetCycle fuel { n with shiftRegister := sr, timer := { n.timer with lastOutput := out } }
    else n

def run (targetCycle : UInt32) (n : NoiseChannel) : NoiseChannel :=
  runLoop targetCycle (n.timer.fuel targetCycle) n

def reset (softReset : Bool) (n : NoiseChannel) : NoiseChannel :=
  { envelope := n.envelope.reset softReset
    timer := { period := periodLookupTable[0]! - 1 }
    shiftRegister := 1 }

/-- A write to $400C-$400F. -/
def write (addr : UInt16) (value : UInt8) (n : NoiseChannel) : NoiseChannel × Bool :=
  let reg := addr &&& 0x03
  if reg == 0 then
    ({ n with envelope := n.envelope.init value }, true)
  else if reg == 2 then
    ({ n with
      timer := { n.timer with period := periodLookupTable[(value &&& 0x0F).toNat]! - 1 }
      modeFlag := value &&& 0x80 != 0 }, false)
  else if reg == 3 then
    let (lc, need) := n.envelope.lengthCounter.load (value >>> 3)
    ({ n with envelope := { n.envelope with lengthCounter := lc, start := true } }, need)
  else (n, false)

end NoiseChannel

/-! ## Delta modulation channel -/

namespace DeltaModulationChannel

def periodLookupTable : Array UInt16 :=
  #[428, 380, 340, 320, 286, 254, 226, 214, 190, 160, 142, 128, 106, 84, 72, 54]

def reset (softReset : Bool) (d : DeltaModulationChannel) : DeltaModulationChannel :=
  let period := periodLookupTable[0]! - 1
  { -- at power-on the sample address is $C000 and the length is 1; a reset keeps them
    sampleAddr := if softReset then d.sampleAddr else 0xC000
    sampleLength := if softReset then d.sampleLength else 1
    bitsRemaining := 8
    -- the timer starts full so that the DMC does not tick on the first cycle
    timer := { period := period, timer := period } }

def initSample (d : DeltaModulationChannel) : DeltaModulationChannel :=
  { d with
    currentAddr := d.sampleAddr
    bytesRemaining := d.sampleLength
    needToRun := d.needToRun || d.sampleLength > 0 }

/-- `DeltaModulationChannel::StartDmcTransfer`: ask the CPU for a DMA when the sample
buffer is empty and there are bytes left. -/
def startDmcTransfer : M Unit := do
  let d := (← getApu).dmc
  if d.bufferEmpty && d.bytesRemaining > 0 then
    Cpu.startDmcTransfer

/-- The timer loop of `DeltaModulationChannel::Run`. The Boolean says whether a DMA was
requested on the way. -/
def runLoop (targetCycle : UInt32) : Nat → Bool → DeltaModulationChannel → Bool × DeltaModulationChannel
  | 0, req, d => (req, d)
  | fuel + 1, req, d =>
    let (expired, timer) := d.timer.run targetCycle
    let d := { d with timer := timer }
    if expired then Id.run do
      let mut d := d
      let mut req := req
      if !d.silenceFlag then
        let bit := d.shiftRegister &&& 0x01
        d := { d with shiftRegister := d.shiftRegister >>> 1 }
        if bit != 0 then
          if d.outputLevel <= 125 then d := { d with outputLevel := d.outputLevel + 2 }
        else
          if d.outputLevel >= 2 then d := { d with outputLevel := d.outputLevel - 2 }
      d := { d with bitsRemaining := d.bitsRemaining - 1 }
      if d.bitsRemaining == 0 then
        d := { d with bitsRemaining := 8 }
        if d.bufferEmpty then
          d := { d with silenceFlag := true }
        else
          d := { d with silenceFlag := false, shiftRegister := d.readBuffer, bufferEmpty := true, needToRun := true }
          -- a channel just enabled through $4015 starts its DMA later (`processClock`)
          if d.transferStartDelay == 0 && d.bytesRemaining > 0 then
            req := true
      d := { d with timer := { d.timer with lastOutput := d.outputLevel } }
      return runLoop targetCycle fuel req d
    else (req, d)

/-- `DeltaModulationChannel::Run`. -/
def run (targetCycle : UInt32) : M Unit := do
  let req ← modifyGet fun s =>
    let d := s.apu.dmc
    let (req, d) := runLoop targetCycle (d.timer.fuel targetCycle) false d
    (req, { s with apu := { s.apu with dmc := d } })
  if req then Cpu.startDmcTransfer

/-- `IrqPending`: would the sample run out, and raise its interrupt, within `cyclesToRun`? -/
def irqPending (cyclesToRun : UInt32) (d : DeltaModulationChannel) : Bool :=
  d.irqEnabled && d.bytesRemaining > 0 &&
    cyclesToRun >= (d.bitsRemaining.toUInt32 + (d.bytesRemaining.toUInt32 - 1) * 8) * d.timer.period.toUInt32

/-- A write to $4010-$4013. -/
def write (addr : UInt16) (value : UInt8) : M Unit := do
  let reg := addr &&& 0x03
  if reg == 0 then
    modApu fun a => { a with dmc := { a.dmc with
      irqEnabled := value &&& 0x80 != 0
      loopFlag := value &&& 0x40 != 0
      timer := { a.dmc.timer with period := periodLookupTable[(value &&& 0x0F).toNat]! - 1 } } }
    if value &&& 0x80 == 0 then
      Cpu.clearIrqSource IRQSource.dmc
  else if reg == 1 then
    -- $4011 sets the output level directly
    let level := value &&& 0x7F
    modApu fun a => { a with dmc := { a.dmc with outputLevel := level, timer := { a.dmc.timer with lastOutput := level } } }
  else if reg == 2 then
    modApu fun a => { a with dmc := { a.dmc with sampleAddr := 0xC000 ||| (value.toUInt16 <<< 6) } }
  else
    modApu fun a => { a with dmc := { a.dmc with sampleLength := (value.toUInt16 <<< 4) ||| 0x0001 } }

/-- `SetDmcReadBuffer`: the CPU hands over the byte its DMA fetched. -/
def setDmcReadBuffer (value : UInt8) : M Unit := do
  let cfg ← getCfg
  if (← getApu).dmc.bytesRemaining > 0 then
    modApu fun a =>
      let d := a.dmc
      -- the address wraps from $FFFF to $8000
      let addr := d.currentAddr + 1
      { a with dmc := { d with
          readBuffer := value
          bufferEmpty := false
          currentAddr := if addr == 0 then 0x8000 else addr
          bytesRemaining := d.bytesRemaining - 1 } }
    let d := (← getApu).dmc
    if d.bytesRemaining == 0 then
      if d.loopFlag then
        modApu fun a => { a with dmc := initSample a.dmc }
      else if d.irqEnabled then
        Cpu.setIrqSource IRQSource.dmc
  let d := (← getApu).dmc
  if d.sampleLength == 1 && !d.loopFlag then
    -- a one-byte sample whose DMA ends as the bit counter resets asks for another DMA
    if d.bitsRemaining == 8 && d.timer.timer == d.timer.period && cfg.enableDmcSampleDuplicationGlitch then
      modApu fun a => { a with dmc := initSample { a.dmc with
        shiftRegister := a.dmc.readBuffer, silenceFlag := false, bufferEmpty := true } }
      startDmcTransfer
    else if d.bitsRemaining == 1 && d.timer.timer < 2 then
      -- one APU cycle earlier: the DMA starts and is aborted a cycle later
      modApu fun a => { a with dmc := { initSample { a.dmc with
        shiftRegister := a.dmc.readBuffer, bufferEmpty := false } with disableDelay := 3 } }

/-- `DeltaModulationChannel::SetEnabled`: bit 4 of a write to $4015. -/
def setEnabled (enabled : Bool) : M Unit := do
  let evenCycle := (← getCpu).cycleCount &&& 0x01 == 0
  modApu fun a =>
    let d := a.dmc
    if !enabled then
      -- disabling takes effect one APU cycle late
      { a with dmc := { d with
          disableDelay := if d.disableDelay == 0 then (if evenCycle then 2 else 3) else d.disableDelay
          needToRun := true } }
    else if d.bytesRemaining == 0 then
      { a with dmc := { initSample d with
          transferStartDelay := if evenCycle then 2 else 3
          needToRun := true } }
    else a

/-- `DeltaModulationChannel::ProcessClock`: the delayed disable and the delayed first DMA. -/
def processClock : M Unit := do
  let d := (← getApu).dmc
  if d.disableDelay != 0 then
    modApu fun a => { a with dmc := { a.dmc with disableDelay := a.dmc.disableDelay - 1 } }
    if d.disableDelay == 1 then
      modApu fun a => { a with dmc := { a.dmc with bytesRemaining := 0 } }
      -- abort a transfer that has not fully started
      Cpu.stopDmcTransfer
  if d.transferStartDelay != 0 then
    modApu fun a => { a with dmc := { a.dmc with transferStartDelay := a.dmc.transferStartDelay - 1 } }
    if d.transferStartDelay == 1 then
      startDmcTransfer
  modApu fun a =>
    let d := a.dmc
    { a with dmc := { d with needToRun := d.disableDelay != 0 || d.transferStartDelay != 0 || d.bytesRemaining != 0 } }

end DeltaModulationChannel

/-! ## Frame counter -/

namespace ApuFrameCounter

inductive FrameType where
  | none | quarterFrame | halfFrame
  deriving DecidableEq

def stepCycles : Array Int32 :=
  #[7457, 14913, 22371, 29828, 29829, 29830,
    7457, 14913, 22371, 29829, 37281, 37282]

def frameType (step : UInt32) : FrameType :=
  if step == 0 || step == 2 then .quarterFrame
  else if step == 1 || step == 4 then .halfFrame
  else .none

@[inline] def currentStepCycle (f : ApuFrameCounter) : Int32 :=
  stepCycles[(f.stepMode * 6 + f.currentStep).toNat]!

def reset (softReset : Bool) (f : ApuFrameCounter) : ApuFrameCounter :=
  -- the mode written to $4017 survives a reset; reset acts as if $4017 were written again
  let stepMode := if softReset then f.stepMode else 0
  { stepMode := stepMode
    newValue := if stepMode != 0 then 0x80 else 0x00
    writeDelayCounter := 3 }

/-- `NeedToRun`: a write is pending, a tick is being blocked, or a step is at most one
cycle away. -/
def needToRun (cyclesToRun : UInt32) (f : ApuFrameCounter) : Bool :=
  f.newValue >= 0 || f.blockFrameCounterTick > 0 ||
    f.previousCycle + cyclesToRun.toInt32 >= currentStepCycle f - 1

end ApuFrameCounter

namespace Apu

/-- `NesApu::FrameCounterTick`: clock the envelopes and the linear counter, and on half
frames the length counters and sweeps too. -/
def frameCounterTick (type : ApuFrameCounter.FrameType) (a : Apu) : Apu :=
  let a := { a with
    square1 := a.square1.tickEnvelope
    square2 := a.square2.tickEnvelope
    triangle := a.triangle.tickLinearCounter
    noise := { a.noise with envelope := a.noise.envelope.tick } }
  if type == .halfFrame then
    { a with
      square1 := a.square1.tickLengthCounter.tickSweep
      square2 := a.square2.tickLengthCounter.tickSweep
      triangle := { a.triangle with lengthCounter := a.triangle.lengthCounter.tick }
      noise := { a.noise with envelope := { a.noise.envelope with lengthCounter := a.noise.envelope.lengthCounter.tick } } }
  else a

@[inline] def modFc (f : ApuFrameCounter → ApuFrameCounter) : M Unit :=
  modApu fun a => { a with frameCounter := f a.frameCounter }

/-- `ApuFrameCounter::Run`: advance the frame counter by at most `cyclesToRun` cycles,
stopping at the next step. Returns the cycles used and the cycles left. -/
def frameCounterRun (cyclesToRun : Int32) : M (UInt32 × Int32) := do
  let f := (← getApu).frameCounter
  let stepCycle := ApuFrameCounter.currentStepCycle f
  let mut cyclesRan : UInt32 := 0
  let mut cyclesLeft := cyclesToRun
  if f.previousCycle + cyclesToRun >= stepCycle then
    if f.stepMode == 0 && f.currentStep >= 3 then
      -- the interrupt flag is set on the last three cycles of 4-step mode
      modFc fun f => { f with irqFlag := true, irqFlagClearClock := 0 }
      if !f.inhibitIRQ then
        Cpu.setIrqSource IRQSource.frameCounter
      else if f.currentStep == 5 then
        modFc fun f => { f with irqFlag := false, irqFlagClearClock := 0 }
    let type := ApuFrameCounter.frameType f.currentStep
    if type != .none && f.blockFrameCounterTick == 0 then
      modApu (frameCounterTick type)
      -- a write to $4017 cannot clock the units again on the next two cycles
      modFc fun f => { f with blockFrameCounterTick := 2 }
    cyclesRan := if stepCycle < f.previousCycle then 0 else (stepCycle - f.previousCycle).toUInt32
    cyclesLeft := cyclesToRun - cyclesRan.toInt32
    let ran := cyclesRan
    modFc fun f =>
      if f.currentStep + 1 == 6 then { f with currentStep := 0, previousCycle := 0 }
      else { f with currentStep := f.currentStep + 1, previousCycle := f.previousCycle + ran.toInt32 }
  else
    cyclesRan := cyclesToRun.toUInt32
    cyclesLeft := 0
    modFc fun f => { f with previousCycle := f.previousCycle + cyclesToRun }
  let f := (← getApu).frameCounter
  if f.newValue >= 0 then
    modFc fun f => { f with writeDelayCounter := f.writeDelayCounter - 1 }
    if f.writeDelayCounter - 1 == 0 then
      -- the value written to $4017 takes effect now
      let stepMode : UInt32 := if f.newValue &&& 0x80 == 0x80 then 1 else 0
      modFc fun f => { f with stepMode := stepMode, writeDelayCounter := -1, currentStep := 0, previousCycle := 0, newValue := -1 }
      if stepMode != 0 && f.blockFrameCounterTick == 0 then
        -- 5-step mode clocks the quarter and half frame units at once
        modApu (frameCounterTick .halfFrame)
        modFc fun f => { f with blockFrameCounterTick := 2 }
  modFc fun f => if f.blockFrameCounterTick > 0 then { f with blockFrameCounterTick := f.blockFrameCounterTick - 1 } else f
  return (cyclesRan, cyclesLeft)

/-- The loop of `NesApu::Run`. -/
def runLoop : Nat → Int32 → M Unit
  | 0, _ => pure ()
  | fuel + 1, cyclesToRun => do
    if cyclesToRun > 0 then
      let (ran, left) ← frameCounterRun cyclesToRun
      modApu fun a =>
        let target := a.previousCycle + ran
        -- length counters reload after the frame counter has had its chance to clock them
        { a with
          previousCycle := target
          square1 := a.square1.reloadLengthCounter.run target
          square2 := a.square2.reloadLengthCounter.run target
          noise := NoiseChannel.run target { a.noise with envelope := { a.noise.envelope with lengthCounter := a.noise.envelope.lengthCounter.reloadCounter } }
          triangle := TriangleChannel.run target { a.triangle with lengthCounter := a.triangle.lengthCounter.reloadCounter } }
      DeltaModulationChannel.run (← getApu).previousCycle
      runLoop fuel left

/-- `NesApu::Run`: bring the frame counter and the channels up to the current cycle. -/
def run : M Unit := do
  let a ← getApu
  let cyclesToRun := (a.currentCycle - a.previousCycle).toInt32
  runLoop (cyclesToRun.toInt.toNat + 16) cyclesToRun

/-- `NesApu::NeedToRun`. -/
def checkNeedToRun : M Bool := do
  if (← getApu).dmc.needToRun then
    DeltaModulationChannel.processClock
  let a ← getApu
  if a.dmc.needToRun || a.needToRun then
    modApu fun a => { a with needToRun := false }
    return true
  let cyclesToRun := a.currentCycle - a.previousCycle
  return a.frameCounter.needToRun cyclesToRun || a.dmc.irqPending cyclesToRun

/-- `NesApu::EndFrame`. -/
def endFrame : M Unit := do
  DeltaModulationChannel.processClock
  run
  modApu fun a => { a with
    square1 := { a.square1 with timer := { a.square1.timer with previousCycle := 0 } }
    square2 := { a.square2 with timer := { a.square2.timer with previousCycle := 0 } }
    triangle := { a.triangle with timer := { a.triangle.timer with previousCycle := 0 } }
    noise := { a.noise with timer := { a.noise.timer with previousCycle := 0 } }
    dmc := { a.dmc with timer := { a.dmc.timer with previousCycle := 0 } }
    currentCycle := 0
    previousCycle := 0 }

/-- `NesApu::Exec`: one CPU cycle. -/
def exec : M Unit := do
  modApu fun a => { a with currentCycle := a.currentCycle + 1 }
  if (← getApu).currentCycle == cycleLength - 1 then
    endFrame
  else if ← checkNeedToRun then
    run

/-- `ApuFrameCounter::GetIrqFlag`. Reading the flag starts its own clearing: it goes
away at the start of the next APU cycle. -/
def getFrameIrqFlag : M Bool := do
  let f := (← getApu).frameCounter
  if f.irqFlag then
    let clock := (← getCpu).cycleCount
    if f.irqFlagClearClock == 0 then
      modFc fun f => { f with irqFlagClearClock := clock + (if clock &&& 0x01 != 0 then 2 else 1) }
    else if clock >= f.irqFlagClearClock then
      modFc fun f => { f with irqFlagClearClock := 0, irqFlag := false }
  return (← getApu).frameCounter.irqFlag

/-- `NesApu::GetStatus`. -/
def getStatus : M UInt8 := do
  let a ← getApu
  let frameIrq ← getFrameIrqFlag
  let dmcIrq ← Cpu.hasIrqSource IRQSource.dmc
  return b2u8 (a.square1.envelope.lengthCounter.counter > 0) |||
    (b2u8 (a.square2.envelope.lengthCounter.counter > 0) <<< 1) |||
    (b2u8 (a.triangle.lengthCounter.counter > 0) <<< 2) |||
    (b2u8 (a.noise.envelope.lengthCounter.counter > 0) <<< 3) |||
    (b2u8 (a.dmc.bytesRemaining > 0) <<< 4) |||
    (b2u8 frameIrq <<< 6) |||
    (b2u8 dmcIrq <<< 7)

/-- `NesApu::ReadRam`: a CPU read of $4015 or $4018-$401A. `openBus` is what is on the
data bus; bit 5 of $4015 is not driven. -/
def readRam (addr : UInt16) (openBus : UInt8) : M UInt8 := do
  run
  if addr == 0x4015 then
    let status := (← getStatus) ||| (openBus &&& 0x20)
    -- reading $4015 acknowledges the frame counter interrupt
    Cpu.clearIrqSource IRQSource.frameCounter
    return status
  else
    -- $4018-$401A only exist in the CPU's test mode
    return openBus

/-- All CPU writes to $4000-$4013, $4015 and $4017. -/
def writeRam (addr : UInt16) (value : UInt8) : M Unit := do
  run
  if addr < 0x4004 then
    modApu fun a => let (q, need) := a.square1.write addr value; { a with square1 := q, needToRun := a.needToRun || need }
  else if addr < 0x4008 then
    modApu fun a => let (q, need) := a.square2.write addr value; { a with square2 := q, needToRun := a.needToRun || need }
  else if addr < 0x400C then
    modApu fun a => let (t, need) := a.triangle.write addr value; { a with triangle := t, needToRun := a.needToRun || need }
  else if addr < 0x4010 then
    modApu fun a => let (n, need) := a.noise.write addr value; { a with noise := n, needToRun := a.needToRun || need }
  else if addr < 0x4014 then
    DeltaModulationChannel.write addr value
  else if addr == 0x4015 then
    -- the DMC interrupt is acknowledged first: enabling the DMC can raise it again
    Cpu.clearIrqSource IRQSource.dmc
    modApu fun a => { a with
      square1 := a.square1.setEnabled (value &&& 0x01 != 0)
      square2 := a.square2.setEnabled (value &&& 0x02 != 0)
      triangle := { a.triangle with lengthCounter := a.triangle.lengthCounter.setEnabled (value &&& 0x04 != 0) }
      noise := { a.noise with envelope := { a.noise.envelope with lengthCounter := a.noise.envelope.lengthCounter.setEnabled (value &&& 0x08 != 0) } } }
    DeltaModulationChannel.setEnabled (value &&& 0x10 != 0)
  else if addr == 0x4017 then
    -- the new mode takes effect 3 or 4 CPU cycles later, depending on the cycle's parity
    let odd := (← getCpu).cycleCount &&& 0x01 != 0
    let inhibit := value &&& 0x40 != 0
    modFc fun f =>
      let f := { f with newValue := value.toUInt16.toInt16, writeDelayCounter := if odd then 4 else 3, inhibitIRQ := inhibit }
      if inhibit then { f with irqFlag := false, irqFlagClearClock := 0 } else f
    if inhibit then
      Cpu.clearIrqSource IRQSource.frameCounter

/-- `NesApu::Reset`. -/
def reset (softReset : Bool) : M Unit :=
  modApu fun a => { a with
    apuEnabled := true
    currentCycle := 0
    previousCycle := 0
    square1 := a.square1.reset softReset
    square2 := a.square2.reset softReset
    triangle := a.triangle.reset softReset
    noise := a.noise.reset softReset
    dmc := a.dmc.reset softReset
    frameCounter := a.frameCounter.reset softReset }

end Apu

end NES
