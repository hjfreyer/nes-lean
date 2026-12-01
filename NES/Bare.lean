import NES.Triples
open Std.Do
set_option linter.deprecated false

/-! # The bare machine

What a stretch of game code can observe if it only uses RAM, ROM and the controller
ports: the registers, the RAM, the last value on the bus, and the pads. `Bare.read` and
`Bare.write` say what one bus cycle does to that view. They give up (`none`) on anything
else: another address, the I flag clear, or a controller access while a write to $4016 is
still on its way to the pads.

`Sees k b` says a console looks like the bare machine `b`, and that nothing can disturb
the program: no DMA, no interrupt, sample channel idle, NMI output off. -/

namespace NES

/-- The controller ports as a program sees them. `held1` and `held2` are the buttons the
pads see; they are assumed steady (what the person holds is what was last sampled).
`pending` is a write to $4016 that has not reached the pads: the value, and whether a
cycle has passed since. The pads see it one or two cycles after the write, depending on
the CPU cycle's parity, so the bare machine waits for two. -/
structure Port where
  pad1 : Controller := {}
  pad2 : Controller := {}
  held1 : UInt8 := 0
  held2 : UInt8 := 0
  pending : Option (UInt8 × Bool) := none
  /-- the value last written to $4016 -/
  lastWrite : UInt8 := 0
  deriving DecidableEq, Inhabited

/-- The pads see a write of `v` to $4016. -/
def Port.strobe (p : Port) (v : UInt8) : Port :=
  { p with
    pad1 := ControlManager.padStrobe v p.held1 p.pad1
    pad2 := ControlManager.padStrobe v p.held2 p.pad2
    pending := none, lastWrite := v }

/-- One bus cycle begins. -/
def Port.tick (p : Port) : Port :=
  match p.pending with
  | none => p
  | some (v, false) => { p with pending := some (v, true) }
  | some (v, true) => p.strobe v

/-- The bare machine. The ROM is fixed. -/
structure Bare where
  regs : Regs
  ram : ByteArray
  bus : UInt8 := 0
  port : Port := {}

/-- What a read of RAM or ROM returns. -/
def busByte (r : ByteArray) (k : Cartridge) (addr : UInt16) : UInt8 :=
  if addr < 0x2000 then r[(addr &&& 0x07FF).toNat]! else k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!

/-- A read of $4016 or $4017: one button is shifted out. The top three bits keep the
value on the bus. -/
def Port.read (p : Port) (addr : UInt16) (bus : UInt8) : UInt8 × Port :=
  if addr = 0x4016 then
    ((bus &&& 0xE0) ||| (ControlManager.padRead p.held1 p.pad1).1,
      { p with pad1 := (ControlManager.padRead p.held1 p.pad1).2 })
  else
    ((bus &&& 0xE0) ||| (ControlManager.padRead p.held2 p.pad2).1,
      { p with pad2 := (ControlManager.padRead p.held2 p.pad2).2 })

/-- One read cycle on the bare machine. -/
def Bare.read (k : Cartridge) (addr : UInt16) (b : Bare) : Option (UInt8 × Bare) :=
  if b.regs.ps &&& PSFlags.interrupt = 0 then none
  else if addr < 0x2000 ∨ addr ≥ 0x8000 then
    some (busByte b.ram k addr, { b with bus := busByte b.ram k addr, port := b.port.tick })
  else if (addr = 0x4016 ∨ addr = 0x4017) ∧ b.port.tick.pending = none then
    some ((b.port.tick.read addr b.bus).1,
      { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 })
  else none

/-- One write cycle on the bare machine. -/
def Bare.write (addr : UInt16) (v : UInt8) (b : Bare) : Option Bare :=
  if b.regs.ps &&& PSFlags.interrupt = 0 then none
  else if addr < 0x2000 then
    some { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }
  else if addr = 0x4016 ∧ b.port.tick.pending = none then
    some { b with bus := v, port := { b.port.tick with pending := some (v, false) } }
  else none

/-- The console's controller state agrees with the bare machine's. -/
def PortOk (p : Port) (v : PadsView) (h : Held) : Prop :=
  h.pad1 = p.held1 ∧ h.next.pad1 = p.held1 ∧ h.pad2 = p.held2 ∧ h.next.pad2 = p.held2 ∧
  match p.pending with
  | none => v = { pad1 := p.pad1, pad2 := p.pad2, writePending := 0, writeValue := p.lastWrite }
  | some (w, false) =>
    v = { pad1 := p.pad1, pad2 := p.pad2, writePending := 1, writeValue := w } ∨
    v = { pad1 := p.pad1, pad2 := p.pad2, writePending := 2, writeValue := w }
  | some (w, true) =>
    v = { pad1 := p.pad1, pad2 := p.pad2, writePending := 1, writeValue := w } ∨
    v = { pad1 := (p.strobe w).pad1, pad2 := (p.strobe w).pad2, writePending := 0, writeValue := w }

/-- The console looks like the bare machine `b` with cartridge `k`, and nothing can
disturb a program that stays on the bare machine. -/
abbrev Sees (k : Cartridge) (b : Bare) : Assertion (.arg Console .pure) :=
  fun s => ⌜s.ram = b.ram ∧ s.hw.cart = k ∧ s.hw.cpu.core = b.regs ∧ s.hw.cpu.noDma ∧
    s.hw.apu.dmc.bytesRemaining = 0 ∧ s.hw.ppu.control.nmiOnVerticalBlank = false ∧
    s.hw.mem.openBus = b.bus ∧ PortOk b.port s.hw.ctl.view s.held⌝

end NES
