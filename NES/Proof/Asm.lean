import NES.Proof.Rules

/-! # Instructions as functions of the machine

`Rule.ldaZp` says what a step does when the opcode at the program counter is `lda zp`.
Here the same right-hand side is a function, `Asm.ldaZp z : Bare → Bare`, with the operand
bytes as arguments, so that a stretch of cartridge code can be written down as a Lean
program: a `do` block of instructions that no longer mentions the ROM. `Asm.ldaZp_step`
is the rule again, saying that a step of the machine at such an opcode is that function.

An instruction with two outcomes has one function for each (`Asm.beq_taken`,
`Asm.beq_not`, `Asm.ldaIndY`, `Asm.ldaIndYCross`); the step theorem's side conditions say
which applies. Operand names: `o1` and `o2` are the bytes after the opcode. For a taken
branch `o2` is the byte after the instruction, which the CPU also reads.

This file is written by `scripts/gen_rules.py` from the rules; do not edit it. -/

set_option linter.unusedVariables false

namespace NES

open Bare (B)

variable (k : Cartridge) (a x y sp : UInt8) (pc : UInt16) (ps : UInt8) (ram : ByteArray) (bus : UInt8)
  (port : Port) (hw : Trail)

/-- `tax` -/
def Asm.tax (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (a) (y) (sp) (pc + 1) (Cpu.znClear ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.tax_step (hop : busByte ram k pc = 0xaa) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.tax (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.tax k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `tay` -/
def Asm.tay (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (a) (sp) (pc + 1) (Cpu.znClear ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.tay_step (hop : busByte ram k pc = 0xa8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.tay (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.tay k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `txa` -/
def Asm.txa (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (x) (x) (y) (sp) (pc + 1) (Cpu.znClear ps x) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.txa_step (hop : busByte ram k pc = 0x8a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.txa (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.txa k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `tya` -/
def Asm.tya (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (y) (x) (y) (sp) (pc + 1) (Cpu.znClear ps y) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.tya_step (hop : busByte ram k pc = 0x98) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.tya (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.tya k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `tsx` -/
def Asm.tsx (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (sp) (y) (sp) (pc + 1) (Cpu.znClear ps sp) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.tsx_step (hop : busByte ram k pc = 0xba) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.tsx (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.tsx k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `txs` -/
def Asm.txs (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (x) (pc + 1) (ps) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.txs_step (hop : busByte ram k pc = 0x9a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.txs (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.txs k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `inx` -/
def Asm.inx (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x + 1) (y) (sp) (pc + 1) (Cpu.znClear ps (x + 1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.inx_step (hop : busByte ram k pc = 0xe8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.inx (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.inx k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `iny` -/
def Asm.iny (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y + 1) (sp) (pc + 1) (Cpu.znClear ps (y + 1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.iny_step (hop : busByte ram k pc = 0xc8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.iny (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.iny k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `dex` -/
def Asm.dex (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x - 1) (y) (sp) (pc + 1) (Cpu.znClear ps (x - 1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.dex_step (hop : busByte ram k pc = 0xca) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.dex (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.dex k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `dey` -/
def Asm.dey (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y - 1) (sp) (pc + 1) (Cpu.znClear ps (y - 1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.dey_step (hop : busByte ram k pc = 0x88) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.dey (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.dey k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `clc` -/
def Asm.clc (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1) (ps &&& ~~~PSFlags.carry) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.clc_step (hop : busByte ram k pc = 0x18) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.clc (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.clc k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sec` -/
def Asm.sec (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1) (ps ||| PSFlags.carry) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.sec_step (hop : busByte ram k pc = 0x38) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sec (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sec k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `nop` -/
def Asm.nop (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1) (ps) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.nop_step (hop : busByte ram k pc = 0xea) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.nop (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.nop k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `lsr a` -/
def Asm.lsrA (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a >>> 1) (x) (y) (sp) (pc + 1) (lsrPS ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.lsrA_step (hop : busByte ram k pc = 0x4a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.lsrA (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.lsrA k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `asl a` -/
def Asm.aslA (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a <<< 1) (x) (y) (sp) (pc + 1) (aslPS ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.aslA_step (hop : busByte ram k pc = 0x0a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.aslA (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.aslA k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `rol a` -/
def Asm.rolA (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (rolVal ps a) (x) (y) (sp) (pc + 1) (rolPS ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.rolA_step (hop : busByte ram k pc = 0x2a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.rolA (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.rolA k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ror a` -/
def Asm.rorA (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (rorVal ps a) (x) (y) (sp) (pc + 1) (rorPS ps a) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.rorA_step (hop : busByte ram k pc = 0x6a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.rorA (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.rorA k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `lda #v` -/
def Asm.ldaImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (o1) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.ldaImm_step (hop : busByte ram k pc = 0xa9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `lda zp` -/
def Asm.ldaZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (ram[o1.toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.ldaZp_step (hop : busByte ram k pc = 0xa5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `lda abs` -/
def Asm.ldaAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.ldaAbs_step (hop : busByte ram k pc = 0xad) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `lda abs,x` -/
def Asm.ldaAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.ldaAbsX_step (hop : busByte ram k pc = 0xbd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `lda abs,y` -/
def Asm.ldaAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.ldaAbsY_step (hop : busByte ram k pc = 0xb9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `ldx #v` -/
def Asm.ldxImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (o1) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.ldxImm_step (hop : busByte ram k pc = 0xa2) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldxImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldxImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ldx zp` -/
def Asm.ldxZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (ram[o1.toNat]!) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.ldxZp_step (hop : busByte ram k pc = 0xa6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldxZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldxZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ldx abs` -/
def Asm.ldxAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.ldxAbs_step (hop : busByte ram k pc = 0xae) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldxAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldxAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `ldx abs,y` -/
def Asm.ldxAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.ldxAbsY_step (hop : busByte ram k pc = 0xbe) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldxAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldxAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `ldy #v` -/
def Asm.ldyImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (o1) (sp) (pc + 1 + 1) (Cpu.znClear ps (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.ldyImm_step (hop : busByte ram k pc = 0xa0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldyImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldyImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ldy zp` -/
def Asm.ldyZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (ram[o1.toNat]!) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.ldyZp_step (hop : busByte ram k pc = 0xa4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldyZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldyZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ldy abs` -/
def Asm.ldyAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.ldyAbs_step (hop : busByte ram k pc = 0xac) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldyAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldyAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `ldy abs,x` -/
def Asm.ldyAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.ldyAbsX_step (hop : busByte ram k pc = 0xbc) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldyAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldyAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `ora #v` -/
def Asm.oraImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| o1) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.oraImm_step (hop : busByte ram k pc = 0x09) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ora zp` -/
def Asm.oraZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| ram[o1.toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.oraZp_step (hop : busByte ram k pc = 0x05) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ora abs` -/
def Asm.oraAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.oraAbs_step (hop : busByte ram k pc = 0x0d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `ora abs,x` -/
def Asm.oraAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.oraAbsX_step (hop : busByte ram k pc = 0x1d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `ora abs,y` -/
def Asm.oraAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.oraAbsY_step (hop : busByte ram k pc = 0x19) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `and #v` -/
def Asm.andImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& o1) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.andImm_step (hop : busByte ram k pc = 0x29) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `and zp` -/
def Asm.andZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& ram[o1.toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.andZp_step (hop : busByte ram k pc = 0x25) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `and abs` -/
def Asm.andAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.andAbs_step (hop : busByte ram k pc = 0x2d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `and abs,x` -/
def Asm.andAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.andAbsX_step (hop : busByte ram k pc = 0x3d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `and abs,y` -/
def Asm.andAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.andAbsY_step (hop : busByte ram k pc = 0x39) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `eor #v` -/
def Asm.eorImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ o1) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.eorImm_step (hop : busByte ram k pc = 0x49) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `eor zp` -/
def Asm.eorZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ ram[o1.toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.eorZp_step (hop : busByte ram k pc = 0x45) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `eor abs` -/
def Asm.eorAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.eorAbs_step (hop : busByte ram k pc = 0x4d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `eor abs,x` -/
def Asm.eorAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.eorAbsX_step (hop : busByte ram k pc = 0x5d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `eor abs,y` -/
def Asm.eorAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.eorAbsY_step (hop : busByte ram k pc = 0x59) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `cmp #v` -/
def Asm.cmpImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.cmpImm_step (hop : busByte ram k pc = 0xc9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cmp zp` -/
def Asm.cmpZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.cmpZp_step (hop : busByte ram k pc = 0xc5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cmp abs` -/
def Asm.cmpAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.cmpAbs_step (hop : busByte ram k pc = 0xcd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `cmp abs,x` -/
def Asm.cmpAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.cmpAbsX_step (hop : busByte ram k pc = 0xdd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `cmp abs,y` -/
def Asm.cmpAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.cmpAbsY_step (hop : busByte ram k pc = 0xd9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `cpx #v` -/
def Asm.cpxImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps x (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.cpxImm_step (hop : busByte ram k pc = 0xe0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpxImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpxImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cpx zp` -/
def Asm.cpxZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps x (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.cpxZp_step (hop : busByte ram k pc = 0xe4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpxZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpxZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cpx abs` -/
def Asm.cpxAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps x (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.cpxAbs_step (hop : busByte ram k pc = 0xec) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpxAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpxAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `cpy #v` -/
def Asm.cpyImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps y (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.cpyImm_step (hop : busByte ram k pc = 0xc0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpyImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpyImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cpy zp` -/
def Asm.cpyZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps y (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.cpyZp_step (hop : busByte ram k pc = 0xc4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpyZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpyZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cpy abs` -/
def Asm.cpyAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps y (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.cpyAbs_step (hop : busByte ram k pc = 0xcc) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cpyAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cpyAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `adc #v` -/
def Asm.adcImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (o1)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (o1)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.adcImm_step (hop : busByte ram k pc = 0x69) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `adc zp` -/
def Asm.adcZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (ram[o1.toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[o1.toNat]!)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.adcZp_step (hop : busByte ram k pc = 0x65) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `adc abs` -/
def Asm.adcAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.adcAbs_step (hop : busByte ram k pc = 0x6d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `adc abs,x` -/
def Asm.adcAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.adcAbsX_step (hop : busByte ram k pc = 0x7d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `adc abs,y` -/
def Asm.adcAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.adcAbsY_step (hop : busByte ram k pc = 0x79) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `sbc #v` -/
def Asm.sbcImm (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((o1) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((o1) ^^^ 0xFF)) (ram) (o1)
        (port.tick.tick) (hw.run [.R, .R])

theorem Asm.sbcImm_step (hop : busByte ram k pc = 0xe9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcImm (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcImm k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sbc zp` -/
def Asm.sbcZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((ram[o1.toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[o1.toNat]!) ^^^ 0xFF)) (ram) (ram[o1.toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])

theorem Asm.sbcZp_step (hop : busByte ram k pc = 0xe5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sbc abs` -/
def Asm.sbcAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k (absAddr o1 o2) ram o2 port.tick.tick.tick)
        (Mem.rport (absAddr o1 o2) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr o1 o2)])

theorem Asm.sbcAbs_step (hop : busByte ram k pc = 0xed) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hI

/-- `sbc abs,x` -/
def Asm.sbcAbsX (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k ((absAddr o1 o2) + x.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + x.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + x.toUInt16)])

theorem Asm.sbcAbsX_step (hop : busByte ram k pc = 0xfd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcAbsX k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `sbc abs,y` -/
def Asm.sbcAbsY (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k ((absAddr o1 o2) + y.toUInt16) ram o2 port.tick.tick.tick)
        (Mem.rport ((absAddr o1 o2) + y.toUInt16) o2 port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr o1 o2) + y.toUInt16)])

theorem Asm.sbcAbsY_step (hop : busByte ram k pc = 0xf9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcAbsY k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hr hnc hI

/-- `sta zp` -/
def Asm.staZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! o1.toNat a) (a)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])

theorem Asm.staZp_step (hop : busByte ram k pc = 0x85) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.staZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.staZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sta abs` -/
def Asm.staAbs (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr o1 o2) a ram) (a)
        (Mem.wport (absAddr o1 o2) a port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr o1 o2) a])

theorem Asm.staAbs_step (hop : busByte ram k pc = 0x8d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.staAbs (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.staAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hw' hI

/-- `sta abs,x` to RAM, no page crossed` -/
def Asm.staAbsX (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (ram.set! (((absAddr o1 o2) + x.toUInt16) &&& 0x07FF).toNat a) (a)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .W])

theorem Asm.staAbsX_step (hop : busByte ram k pc = 0x9d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) < 0x2000)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.staAbsX (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.staAbsX k a x y sp pc ps ram bus port hw hop h0 h1 h2 hram hnc hI

/-- `sta abs,y` to RAM, no page crossed` -/
def Asm.staAbsY (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (ram.set! (((absAddr o1 o2) + y.toUInt16) &&& 0x07FF).toNat a) (a)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .W])

theorem Asm.staAbsY_step (hop : busByte ram k pc = 0x99) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) < 0x2000)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.staAbsY (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.staAbsY k a x y sp pc ps ram bus port hw hop h0 h1 h2 hram hnc hI

/-- `stx zp` -/
def Asm.stxZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! o1.toNat x) (x)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])

theorem Asm.stxZp_step (hop : busByte ram k pc = 0x86) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.stxZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.stxZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `stx abs` -/
def Asm.stxAbs (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr o1 o2) x ram) (x)
        (Mem.wport (absAddr o1 o2) x port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr o1 o2) x])

theorem Asm.stxAbs_step (hop : busByte ram k pc = 0x8e) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.stxAbs (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.stxAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hw' hI

/-- `sty zp` -/
def Asm.styZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! o1.toNat y) (y)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])

theorem Asm.styZp_step (hop : busByte ram k pc = 0x84) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.styZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.styZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sty abs` -/
def Asm.styAbs (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr o1 o2) y ram) (y)
        (Mem.wport (absAddr o1 o2) y port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr o1 o2) y])

theorem Asm.styAbs_step (hop : busByte ram k pc = 0x8c) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.styAbs (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.styAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hw' hI

/-- `lda zp,x` -/
def Asm.ldaZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (ram[(o1 + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.ldaZpX_step (hop : busByte ram k pc = 0xb5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ldy zp,x` -/
def Asm.ldyZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (ram[(o1 + x).toNat]!) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.ldyZpX_step (hop : busByte ram k pc = 0xb4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldyZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldyZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `ora zp,x` -/
def Asm.oraZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| ram[(o1 + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.oraZpX_step (hop : busByte ram k pc = 0x15) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `eor zp,x` -/
def Asm.eorZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ ram[(o1 + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.eorZpX_step (hop : busByte ram k pc = 0x55) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `cmp zp,x` -/
def Asm.cmpZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.cmpZpX_step (hop : busByte ram k pc = 0xd5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `adc zp,x` -/
def Asm.adcZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (ram[(o1 + x).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.adcZpX_step (hop : busByte ram k pc = 0x75) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sbc zp,x` -/
def Asm.sbcZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((ram[(o1 + x).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(o1 + x).toNat]!) ^^^ 0xFF)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.sbcZpX_step (hop : busByte ram k pc = 0xf5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `and zp,x` -/
def Asm.andZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& ram[(o1 + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(o1 + x).toNat]!)) (ram) (ram[(o1 + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])

theorem Asm.andZpX_step (hop : busByte ram k pc = 0x35) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sta zp,x` -/
def Asm.staZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! (o1 + x).toNat a) (a)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .W])

theorem Asm.staZpX_step (hop : busByte ram k pc = 0x95) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.staZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.staZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `sty zp,x` -/
def Asm.styZpX (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! (o1 + x).toNat y) (y)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .W])

theorem Asm.styZpX_step (hop : busByte ram k pc = 0x94) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.styZpX (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.styZpX k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `lda (zp),y` from RAM, no page crossed` -/
def Asm.ldaIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.ldaIndY_step (hop : busByte ram k pc = 0xb1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `lda (zp),y` from RAM, a page crossed` -/
def Asm.ldaIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.ldaIndYCross_step (hop : busByte ram k pc = 0xb1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.ldaIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.ldaIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `ora (zp),y` from RAM, no page crossed` -/
def Asm.oraIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.oraIndY_step (hop : busByte ram k pc = 0x11) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `ora (zp),y` from RAM, a page crossed` -/
def Asm.oraIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ||| ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.oraIndYCross_step (hop : busByte ram k pc = 0x11) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.oraIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.oraIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `eor (zp),y` from RAM, no page crossed` -/
def Asm.eorIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.eorIndY_step (hop : busByte ram k pc = 0x51) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `eor (zp),y` from RAM, a page crossed` -/
def Asm.eorIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a ^^^ ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.eorIndYCross_step (hop : busByte ram k pc = 0x51) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.eorIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.eorIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `cmp (zp),y` from RAM, no page crossed` -/
def Asm.cmpIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.cmpIndY_step (hop : busByte ram k pc = 0xd1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `cmp (zp),y` from RAM, a page crossed` -/
def Asm.cmpIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.cmpIndYCross_step (hop : busByte ram k pc = 0xd1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.cmpIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.cmpIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `adc (zp),y` from RAM, no page crossed` -/
def Asm.adcIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.adcIndY_step (hop : busByte ram k pc = 0x71) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `adc (zp),y` from RAM, a page crossed` -/
def Asm.adcIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.adcIndYCross_step (hop : busByte ram k pc = 0x71) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.adcIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.adcIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `sbc (zp),y` from RAM, no page crossed` -/
def Asm.sbcIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.sbcIndY_step (hop : busByte ram k pc = 0xf1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `sbc (zp),y` from RAM, a page crossed` -/
def Asm.sbcIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (Cpu.adcA ps a ((ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.sbcIndYCross_step (hop : busByte ram k pc = 0xf1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.sbcIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.sbcIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `and (zp),y` from RAM, no page crossed` -/
def Asm.andIndY (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])

theorem Asm.andIndY_step (hop : busByte ram k pc = 0x31) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andIndY (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andIndY k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hI

/-- `and (zp),y` from RAM, a page crossed` -/
def Asm.andIndYCross (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B (a &&& ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[o1.toNat]!.toUInt16 ||| ram[o1.toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.andIndYCross_step (hop : busByte ram k pc = 0x31) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.andIndYCross (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.andIndYCross k a x y sp pc ps ram bus port hw hop h0 h1 hz hram hnc hd hI

/-- `pha` -/
def Asm.pha : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y (sp - 1) (pc + 1) ps (ram.set! (0x100 + sp.toNat) a) a port.tick.tick.tick
        (hw.run [.R, .R, .W])

theorem Asm.pha_step (hop : busByte ram k pc = 0x48) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.pha (B a x y sp pc ps ram bus port hw)) :=
  Rule.pha k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `pla` -/
def Asm.pla : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B ram[0x100 + (sp + 1).toNat]! x y (sp + 1) (pc + 1) (Cpu.znClear ps ram[0x100 + (sp + 1).toNat]!) ram
        ram[0x100 + (sp + 1).toNat]! port.tick.tick.tick.tick (hw.run [.R, .R, .R, .R])

theorem Asm.pla_step (hop : busByte ram k pc = 0x68) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.pla (B a x y sp pc ps ram bus port hw)) :=
  Rule.pla k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `jsr`: the address of its own last byte goes on the stack, high byte first. -/
def Asm.jsr (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y (sp - 1 - 1) (absAddr o1 o2) ps
        ((ram.set! (0x100 + sp.toNat) ((pc + 1 + 1) >>> 8).toUInt8).set! (0x100 + (sp - 1).toNat) (pc + 1 + 1).toUInt8)
        o2 port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W, .R])

theorem Asm.jsr_step (hop : busByte ram k pc = 0x20) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.jsr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.jsr k a x y sp pc ps ram bus port hw hop h0 h1 h2 hI

/-- `rts` -/
def Asm.rts (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y (sp + 1 + 1) (rtsAddr ram sp) ps ram o1
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .R, .R])

theorem Asm.rts_step (hop : busByte ram k pc = 0x60) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.rts (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.rts k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `jmp abs` -/
def Asm.jmpAbs (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (absAddr o1 o2) ps ram
        o2 port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.jmpAbs_step (hop : busByte ram k pc = 0x4c) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.jmpAbs (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.jmpAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hI

/-- `dec abs` on RAM -/
def Asm.decAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1 + 1)
        (Cpu.znClear ps (Mem.rval k (absAddr o1 o2) ram bus port - 1))
        (Mem.wram (absAddr o1 o2)
          (Mem.rval k (absAddr o1 o2) ram bus port - 1) ram)
        (Mem.rval k (absAddr o1 o2) ram bus port - 1)
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .W, .W])

theorem Asm.decAbs_step (hop : busByte ram k pc = 0xce) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.decAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.decAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hram hI

/-- `inc abs` on RAM -/
def Asm.incAbs (k : Cartridge) (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1 + 1)
        (Cpu.znClear ps (Mem.rval k (absAddr o1 o2) ram bus port + 1))
        (Mem.wram (absAddr o1 o2)
          (Mem.rval k (absAddr o1 o2) ram bus port + 1) ram)
        (Mem.rval k (absAddr o1 o2) ram bus port + 1)
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .W, .W])

theorem Asm.incAbs_step (hop : busByte ram k pc = 0xee) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.incAbs k (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.incAbs k a x y sp pc ps ram bus port hw hop h0 h1 h2 hram hI

/-- `dec zp` -/
def Asm.decZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) (Cpu.znClear ps (ram[o1.toNat]! - 1))
        (ram.set! o1.toNat (ram[o1.toNat]! - 1))
        (ram[o1.toNat]! - 1)
        port.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W])

theorem Asm.decZp_step (hop : busByte ram k pc = 0xc6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.decZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.decZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `inc zp` -/
def Asm.incZp (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) (Cpu.znClear ps (ram[o1.toNat]! + 1))
        (ram.set! o1.toNat (ram[o1.toNat]! + 1))
        (ram[o1.toNat]! + 1)
        port.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W])

theorem Asm.incZp_step (hop : busByte ram k pc = 0xe6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.incZp (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.incZp k a x y sp pc ps ram bus port hw hop h0 h1 hI

/-- `bpl`, taken, to an address in the page of the next instruction -/
def Asm.bpl_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bpl_taken_step (hop : busByte ram k pc = 0x10) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative ≠ PSFlags.negative)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bpl_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bpl_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bpl`, not taken -/
def Asm.bpl_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bpl_not_step (hop : busByte ram k pc = 0x10) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative = PSFlags.negative)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bpl_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bpl_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bmi`, taken, to an address in the page of the next instruction -/
def Asm.bmi_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bmi_taken_step (hop : busByte ram k pc = 0x30) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative = PSFlags.negative)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bmi_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bmi_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bmi`, not taken -/
def Asm.bmi_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bmi_not_step (hop : busByte ram k pc = 0x30) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative ≠ PSFlags.negative)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bmi_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bmi_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bvc`, taken, to an address in the page of the next instruction -/
def Asm.bvc_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bvc_taken_step (hop : busByte ram k pc = 0x50) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow ≠ PSFlags.overflow)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bvc_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bvc_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bvc`, not taken -/
def Asm.bvc_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bvc_not_step (hop : busByte ram k pc = 0x50) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow = PSFlags.overflow)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bvc_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bvc_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bvs`, taken, to an address in the page of the next instruction -/
def Asm.bvs_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bvs_taken_step (hop : busByte ram k pc = 0x70) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow = PSFlags.overflow)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bvs_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bvs_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bvs`, not taken -/
def Asm.bvs_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bvs_not_step (hop : busByte ram k pc = 0x70) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow ≠ PSFlags.overflow)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bvs_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bvs_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bcc`, taken, to an address in the page of the next instruction -/
def Asm.bcc_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bcc_taken_step (hop : busByte ram k pc = 0x90) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry ≠ PSFlags.carry)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bcc_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bcc_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bcc`, not taken -/
def Asm.bcc_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bcc_not_step (hop : busByte ram k pc = 0x90) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry = PSFlags.carry)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bcc_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bcc_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bcs`, taken, to an address in the page of the next instruction -/
def Asm.bcs_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bcs_taken_step (hop : busByte ram k pc = 0xb0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry = PSFlags.carry)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bcs_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bcs_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bcs`, not taken -/
def Asm.bcs_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bcs_not_step (hop : busByte ram k pc = 0xb0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry ≠ PSFlags.carry)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bcs_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bcs_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `bne`, taken, to an address in the page of the next instruction -/
def Asm.bne_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.bne_taken_step (hop : busByte ram k pc = 0xd0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero ≠ PSFlags.zero)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bne_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bne_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `bne`, not taken -/
def Asm.bne_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.bne_not_step (hop : busByte ram k pc = 0xd0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero = PSFlags.zero)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.bne_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.bne_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

/-- `beq`, taken, to an address in the page of the next instruction -/
def Asm.beq_taken (o1 : UInt8) (o2 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (relTarget pc o1) ps ram o2
        port.tick.tick.tick (hw.run [.R, .R, .R])

theorem Asm.beq_taken_step (hop : busByte ram k pc = 0xf0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero = PSFlags.zero)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.beq_taken (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.beq_taken k a x y sp pc ps ram bus port hw hop h0 h1 h2 hc hpg hI

/-- `beq`, not taken -/
def Asm.beq_not (o1 : UInt8) : Bare → Bare
  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>
    B a x y sp (pc + 1 + 1) ps ram o1
        port.tick.tick (hw.run [.R, .R])

theorem Asm.beq_not_step (hop : busByte ram k pc = 0xf0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero ≠ PSFlags.zero)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (Asm.beq_not (busByte ram k (pc + 1)) (B a x y sp pc ps ram bus port hw)) :=
  Rule.beq_not k a x y sp pc ps ram bus port hw hop h0 h1 hc hI

end NES
