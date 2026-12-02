import NES.Cpu

/-! # The console without its hardware

What cartridge code does to the registers and to RAM, said without the PPU, the audio
unit, the controllers or any clock. On this machine a read of anything that is not RAM or
ROM returns *any* byte, a write to anything that is not RAM is forgotten (except that the
machine remembers whether the last write to the PPU's control register asked for NMIs),
and an NMI may arrive after any instruction once it is armed. So a statement about every
run of this machine is a statement about the cartridge code whatever the hardware does,
and whatever is held on the controllers.

`Soft.Step` is one instruction, or the interrupt sequence at a point where one may be
taken.
The rule for when an NMI may arrive is deliberately generous. One may be taken after an
instruction if

* a write had turned NMIs on, since the last NMI was taken, before the instruction's last
  bus access (the CPU looks at the NMI line before an instruction's last cycle, so a store
  that turns NMIs on is not followed by one directly, but the instruction after it may
  be), or
* NMIs were on within the last two instructions and sixteen instructions have gone by
  since the last NMI (vertical blanks are a frame apart).

So what it rules out is an NMI directly after an instruction whose last bus access is the
write that turned NMIs on, a second NMI
within sixteen instructions of the last one unless a write turned NMIs on in between, and
an NMI when NMIs have been off for more than two instructions with no such write.

An IRQ may arrive whenever the I flag is clear before or after the instruction.

`NES/SoftRun.lean` proves that a program run on the console is a program run of this
machine. Not yet proved: that the console's NMIs arrive only where this machine allows. -/

namespace NES

/-- The registers, the RAM, and what the machine remembers about NMIs. -/
structure Soft where
  regs : Regs
  ram : ByteArray
  /-- the last write to the PPU's control register asked for NMIs -/
  nmiOn : Bool := false
  /-- a write has turned NMIs on since the last NMI was taken -/
  armed : Bool := false
  /-- 2 if NMIs are on, 1 if they were on one instruction ago, else 0 -/
  hot : Nat := 0
  /-- instructions since the last NMI was taken -/
  age : Nat := 0
  /-- NMIs taken so far -/
  nmis : Nat := 0
  /-- an NMI may be taken right now: the last step was an instruction that allows one -/
  pend : Bool := false
  /-- an IRQ may be taken right now -/
  irqOk : Bool := false
  /-- `armed`, as it was before the last bus access of the instruction under way -/
  late : Bool := false

namespace Soft

/-- RAM or ROM: an address whose reads the hardware cannot change. -/
def isMem (addr : UInt16) : Bool := addr < 0x2000 || addr ≥ 0x8000

/-- What a read of RAM or ROM returns. -/
def peek (rom : ByteArray) (s : Soft) (addr : UInt16) : UInt8 :=
  if addr < 0x2000 then s.ram[(addr &&& 0x07FF).toNat]! else rom[(addr.toNat - 0x8000) % rom.size]!

/-- A bus access that changes nothing else: it only moves `late` on. -/
def touch (s : Soft) : Soft := { s with late := s.armed }

/-- A write. Only RAM keeps it; a write to the PPU's control register is remembered for
its NMI bit. -/
def poke (s : Soft) (addr : UInt16) (v : UInt8) : Soft :=
  if addr < 0x2000 then { s with ram := s.ram.set! (addr &&& 0x07FF).toNat v, late := s.armed }
  else if addr < 0x4000 && addr &&& 7 == 0 then
    { s with nmiOn := v &&& 0x80 != 0, armed := s.armed || v &&& 0x80 != 0, late := s.armed }
  else { s with late := s.armed }

/-- The I flag is clear. -/
def iClear (s : Soft) : Bool := s.regs.ps &&& PSFlags.interrupt == 0

/-- An instruction that began at `s0` has ended. -/
def tick (s0 s : Soft) : Soft :=
  { s with age := s.age + 1, hot := if s.nmiOn then 2 else s.hot - 1,
           pend := s.late || (decide (0 < s0.hot) && decide (16 ≤ s0.age)),
           irqOk := s0.iClear || s.iClear, late := false }

/-- The NMI has been taken. -/
def taken (s : Soft) : Soft :=
  { s with armed := false, age := 0, nmis := s.nmis + 1, pend := false, irqOk := false, late := false }

end Soft

/-- `p` can take the machine from `s` to `s'` with result `a`. `nmi` says which answers
the question "is an NMI due?" may get. -/
def Prog.soft {α} (rom : ByteArray) (nmi : Bool → Prop) : Prog α → Soft → α → Soft → Prop
  | .done a, s, a', s' => a' = a ∧ s' = s
  | .getRegs f, s, a', s' => (f s.regs).soft rom nmi s a' s'
  | .setRegs r f, s, a', s' => (f ()).soft rom nmi { s with regs := r } a' s'
  | .read addr f, s, a', s' =>
    if Soft.isMem addr then (f (s.peek rom addr)).soft rom nmi s.touch a' s'
    else ∃ v, (f v).soft rom nmi s.touch a' s'
  | .write addr v f, s, a', s' => (f ()).soft rom nmi (s.poke addr v) a' s'
  | .cycle f, s, a', s' => ∃ c, (f c).soft rom nmi s a' s'
  | .takeNmi f, s, a', s' => ∃ b, nmi b ∧ (f b).soft rom nmi s a' s'
  | .quirk _ f, s, a', s' => (f ()).soft rom nmi s a' s'

/-- One step: an instruction, or the interrupt sequence where one may be taken. -/
inductive Soft.Step (rom : ByteArray) : Soft → Soft → Prop
  | instr {s s1 : Soft} : Cpu.instr.soft rom (fun _ => True) s () s1 → Step rom s (s.tick s1)
  | nmi {s s2 : Soft} : s.pend = true → Cpu.irq.soft rom (· = true) s () s2 → Step rom s s2.taken
  | irq {s s2 : Soft} : s.irqOk = true → Cpu.irq.soft rom (· = false) s () s2 →
      Step rom s { s2 with pend := false, irqOk := false, late := false }

/-- Reachable in any number of steps. -/
inductive Soft.Reach (rom : ByteArray) : Soft → Soft → Prop
  | refl (s : Soft) : Reach rom s s
  | step {s t u : Soft} : Reach rom s t → Soft.Step rom t u → Reach rom s u

end NES
