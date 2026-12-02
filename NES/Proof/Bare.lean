import NES.Proof.Triples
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

/-- The hardware across one bus cycle of a program that nothing disturbs: the clocks move,
the PPU and the audio catch up, a pending write to $4016 comes a cycle closer, and `mid`
is what the access itself does to the hardware. Nothing here is given any of the
program's data. -/
def Hw.cycle (forRead : Bool) (mid : Hw → Hw) (h : Hw) : Hw :=
  let h := (Cpu.startCpuCycleHw forRead h).2
  let h := mid { h with ctl := ControlManager.stepWrites h.ctl }
  (Cpu.endCpuCycleHw forRead true h).2

/-- The hardware across a read of RAM or ROM. -/
def Hw.rd : Hw → Hw := Hw.cycle true id
/-- The hardware across a write to RAM. -/
def Hw.wr : Hw → Hw := Hw.cycle false id
/-- The hardware across a read of a controller port. -/
def Hw.rdPort : Hw → Hw := Hw.cycle true fun h => { h with ctl := ControlManager.noteRead h.ctl }
/-- The hardware across a write of `v` to $4016. -/
def Hw.wrPort (v : UInt8) : Hw → Hw := Hw.cycle false fun h => (ControlManager.writeRam 0x4016 v h).2

/-- One bus cycle, as far as the hardware can tell: a read (`R`) or a write (`W`) of RAM
or ROM, a read of a controller port (`P`), or a write of `v` to $4016 (`S v`). -/
inductive Tick where
  | R | W | P
  | S (v : UInt8)
  deriving DecidableEq, Repr

def Hw.tick (h : Hw) : Tick → Hw
  | .R => h.rd
  | .W => h.wr
  | .P => h.rdPort
  | .S v => h.wrPort v

/-- The hardware after a list of bus cycles. A stretch of code whose list of cycles is
the same in two runs leaves the same hardware behind in both. -/
def Hw.run (h : Hw) (l : List Tick) : Hw := l.foldl Hw.tick h

theorem Hw.run_nil (h : Hw) : h.run [] = h := rfl

theorem Hw.run_append (h : Hw) (l1 l2 : List Tick) : h.run (l1 ++ l2) = (h.run l1).run l2 :=
  List.foldl_append ..

/-- The hardware as the bare machine carries it: where it started, and the bus cycles
since then, latest first. The hardware itself is `Trail.val`. Keeping the list rather
than the result means that a statement "this code leaves the hardware at `hw.run l`" also
says which cycles the code went through, one instruction at a time. -/
structure Trail where
  start : Hw
  ticks : List Tick := []

namespace Trail

def tick (t : Trail) (x : Tick) : Trail := { t with ticks := x :: t.ticks }
/-- The hardware across a read of RAM or ROM. -/
def rd (t : Trail) : Trail := t.tick .R
/-- The hardware across a write to RAM. -/
def wr (t : Trail) : Trail := t.tick .W
/-- The hardware across a read of a controller port. -/
def rdPort (t : Trail) : Trail := t.tick .P
/-- The hardware across a write of `v` to $4016. -/
def wrPort (v : UInt8) (t : Trail) : Trail := t.tick (.S v)

/-- The trail after a list of bus cycles. -/
def run (t : Trail) (l : List Tick) : Trail := l.foldl Trail.tick t

theorem run_nil (t : Trail) : t.run [] = t := rfl

theorem run_append (t : Trail) (l1 l2 : List Tick) : t.run (l1 ++ l2) = (t.run l1).run l2 :=
  List.foldl_append ..

theorem run_ticks (t : Trail) (l : List Tick) : (t.run l).ticks = l.reverse ++ t.ticks := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp only [run, List.foldl_cons] at ih ⊢; rw [ih]; simp [tick]

theorem run_start (t : Trail) (l : List Tick) : (t.run l).start = t.start := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp only [run, List.foldl_cons] at ih ⊢; rw [ih]; rfl

/-- The hardware a trail stands for. -/
def val (t : Trail) : Hw := t.start.run t.ticks.reverse

theorem val_tick (t : Trail) (x : Tick) : (t.tick x).val = t.val.tick x := by
  simp [val, tick, Hw.run, List.foldl_append]

theorem val_rd (t : Trail) : t.rd.val = t.val.rd := val_tick t .R
theorem val_wr (t : Trail) : t.wr.val = t.val.wr := val_tick t .W
theorem val_rdPort (t : Trail) : t.rdPort.val = t.val.rdPort := val_tick t .P
theorem val_wrPort (v : UInt8) (t : Trail) : (t.wrPort v).val = t.val.wrPort v := val_tick t (.S v)

theorem val_run (t : Trail) (l : List Tick) : (t.run l).val = t.val.run l := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp only [run, Hw.run, List.foldl_cons] at ih ⊢; rw [ih, val_tick]

/-- A trail that starts here. -/
def _root_.NES.Hw.trail (h : Hw) : Trail := { start := h }

theorem _root_.NES.Hw.trail_val (h : Hw) : h.trail.val = h := rfl

end Trail

/-- The bare machine. The ROM is fixed. `hw` is the hardware, which the program cannot
see; each bus cycle moves it along by one of the four functions above. -/
structure Bare where
  regs : Regs
  ram : ByteArray
  bus : UInt8 := 0
  port : Port := {}
  hw : Trail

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
    some (busByte b.ram k addr, { b with bus := busByte b.ram k addr, port := b.port.tick, hw := b.hw.rd })
  else if (addr = 0x4016 ∨ addr = 0x4017) ∧ b.port.tick.pending = none then
    some ((b.port.tick.read addr b.bus).1,
      { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2, hw := b.hw.rdPort })
  else none

/-- One write cycle on the bare machine. -/
def Bare.write (addr : UInt16) (v : UInt8) (b : Bare) : Option Bare :=
  if b.regs.ps &&& PSFlags.interrupt = 0 then none
  else if addr < 0x2000 then
    some { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick, hw := b.hw.wr }
  else if addr = 0x4016 ∧ b.port.tick.pending = none then
    some { b with bus := v, port := { b.port.tick with pending := some (v, false) }, hw := b.hw.wrPort v }
  else none

/-- The console's controller state agrees with the bare machine's. -/
def PortOk (p : Port) (v : PadsView) (h : Held) : Prop :=
  h.pad1 = p.held1 ∧ h.next.pad1 = p.held1 ∧ h.pad2 = p.held2 ∧ h.next.pad2 = p.held2 ∧
  match p.pending with
  | none => h.shift1 = p.pad1 ∧ h.shift2 = p.pad2 ∧ v = { writePending := 0, writeValue := p.lastWrite }
  | some (w, false) =>
    h.shift1 = p.pad1 ∧ h.shift2 = p.pad2 ∧
    (v = { writePending := 1, writeValue := w } ∨ v = { writePending := 2, writeValue := w })
  | some (w, true) =>
    (h.shift1 = p.pad1 ∧ h.shift2 = p.pad2 ∧ v = { writePending := 1, writeValue := w }) ∨
    (h.shift1 = (p.strobe w).pad1 ∧ h.shift2 = (p.strobe w).pad2 ∧ v = { writePending := 0, writeValue := w })

/-- The console looks like the bare machine `b` with cartridge `k`, hardware aside, and
nothing can disturb a program that stays on the bare machine. -/
abbrev Sees (k : Cartridge) (b : Bare) : Assertion (.arg Console .pure) :=
  fun s => ⌜s.ram = b.ram ∧ s.hw.cart = k ∧ s.regs = b.regs ∧ s.hw.cpu.noDma ∧
    s.hw.apu.dmc.bytesRemaining = 0 ∧ s.hw.ppu.control.nmiOnVerticalBlank = false ∧
    s.bus = b.bus ∧ PortOk b.port s.hw.ctl.view s.held⌝

/-- The same, and the hardware is exactly the bare machine's. -/
abbrev SeesHw (k : Cartridge) (b : Bare) : Assertion (.arg Console .pure) :=
  fun s => ⌜(Sees k b s).down ∧ s.hw = b.hw.val⌝

end NES
