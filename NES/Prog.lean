import NES.State

/-! # Instructions as programs over a bus

The 6502's instructions are written once, as programs that can do five things: look at
the registers, change them, read a byte from the bus, write a byte to it, and a few
special requests to the rest of the CPU. `Prog.run` (in `NES.Cpu`) runs such a program on
the whole console, where every bus access is a full cycle of PPU, audio and DMA.
`Prog.bare` runs it on nothing but registers, RAM and ROM. `NES.Refine` proves the two
agree whenever nothing can interrupt the code. -/

namespace NES

/-- The registers a program can see. -/
structure Regs where
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  sp : UInt8 := 0
  pc : UInt16 := 0
  ps : UInt8 := 0
  deriving Inhabited, DecidableEq, Repr

/-- The places where an instruction touches CPU state that is not a register. -/
inductive Quirk where
  /-- a taken branch drops an IRQ that arrived on its last cycle -/
  | branch
  /-- after BRK, the handler's first instruction runs before any NMI -/
  | afterBrk
  /-- the CPU is jammed: no interrupt gets in -/
  | jam
  deriving DecidableEq, Repr

/-- A program over the bus. -/
inductive Prog (α : Type) : Type where
  | done : α → Prog α
  | getRegs : (Regs → Prog α) → Prog α
  | setRegs : Regs → (Unit → Prog α) → Prog α
  | read : UInt16 → (UInt8 → Prog α) → Prog α
  | write : UInt16 → UInt8 → (Unit → Prog α) → Prog α
  /-- the CPU's cycle counter (only the unstable store opcodes look at it) -/
  | cycle : (UInt64 → Prog α) → Prog α
  /-- is an NMI due? If so it is taken: the answer picks the interrupt vector -/
  | takeNmi : (Bool → Prog α) → Prog α
  | quirk : Quirk → (Unit → Prog α) → Prog α

namespace Prog

def bind {α β} : Prog α → (α → Prog β) → Prog β
  | done a, f => f a
  | getRegs k, f => getRegs fun r => (k r).bind f
  | setRegs r k, f => setRegs r fun u => (k u).bind f
  | read a k, f => read a fun v => (k v).bind f
  | write a v k, f => write a v fun u => (k u).bind f
  | cycle k, f => cycle fun c => (k c).bind f
  | takeNmi k, f => takeNmi fun b => (k b).bind f
  | quirk q k, f => quirk q fun u => (k u).bind f

instance : Monad Prog where
  pure := done
  bind := bind

end Prog

namespace Cpu

@[inline] def getRegs : Prog Regs := .getRegs .done
@[inline] def modRegs (f : Regs → Regs) : Prog Unit := .getRegs fun r => .setRegs (f r) .done
@[inline] def busRead (addr : UInt16) : Prog UInt8 := .read addr .done
@[inline] def busWrite (addr : UInt16) (value : UInt8) : Prog Unit := .write addr value .done
@[inline] def cycles : Prog UInt64 := .cycle .done
@[inline] def takeNmi : Prog Bool := .takeNmi .done
@[inline] def quirk (q : Quirk) : Prog Unit := .quirk q .done

end Cpu

end NES
