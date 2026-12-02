import NES.Spec.Cpu

/-! # Which registers an instruction looks at

The one table the analyser of `NES.Proof.Abs` takes on trust from outside the CPU model; it is
proved right in `NES.Proof.DepSound` and `NES.Proof.DepTable`. -/

namespace NES

/-- Which registers an instruction looks at (`r…`) and which it may change (`w…`); for the
status byte, which bits. The program counter and the stack pointer are always known.
`pure`: the instruction writes nothing and falls through to `pc + len`. -/
structure Dep where
  ra : Bool := false
  rx : Bool := false
  ry : Bool := false
  rps : UInt8 := 0
  wa : Bool := false
  wx : Bool := false
  wy : Bool := false
  wps : UInt8 := 0
  pure : Bool := false
  len : UInt16 := 1
  deriving Inhabited, DecidableEq

def Dep.forOp : Op → Option Dep
  | .adc | .sbc => some { ra := true, rps := 0x01, wa := true, wps := 0xC3, pure := true }
  | .and | .eor | .ora => some { ra := true, wa := true, wps := 0x82, pure := true }
  | .aslAcc | .lsrAcc => some { ra := true, wa := true, wps := 0x83 }
  | .rolAcc | .rorAcc => some { ra := true, rps := 0x01, wa := true, wps := 0x83 }
  | .aslMemory | .lsrMemory => some { wps := 0x83 }
  | .rolMemory | .rorMemory => some { rps := 0x01, wps := 0x83 }
  | .bcc | .bcs => some { rps := 0x01 }
  | .beq | .bne => some { rps := 0x02 }
  | .bmi | .bpl => some { rps := 0x80 }
  | .bvc | .bvs => some { rps := 0x40 }
  | .bit => some { ra := true, wps := 0xC2, pure := true }
  | .clc | .sec => some { wps := 0x01 }
  | .cld | .sed => some { wps := 0x08 }
  | .cli | .sei => some { wps := 0x04 }
  | .clv => some { wps := 0x40 }
  | .cpa => some { ra := true, wps := 0x83, pure := true }
  | .cpx => some { rx := true, wps := 0x83, pure := true }
  | .cpy => some { ry := true, wps := 0x83, pure := true }
  | .dec | .inc => some { wps := 0x82 }
  | .dex | .inx => some { rx := true, wx := true, wps := 0x82 }
  | .dey | .iny => some { ry := true, wy := true, wps := 0x82 }
  | .jmpAbs | .jmpInd | .jsr | .rts | .nop => some {}
  | .rti | .plp => some { wps := 0xFF }
  | .lda => some { wa := true, wps := 0x82, pure := true }
  | .ldx => some { wx := true, wps := 0x82, pure := true }
  | .ldy => some { wy := true, wps := 0x82, pure := true }
  | .pha | .sta => some { ra := true }
  | .php => some { rps := 0xFF }
  | .pla => some { wa := true, wps := 0x82 }
  | .stx | .txs => some { rx := true }
  | .sty => some { ry := true }
  | .tax => some { ra := true, wx := true, wps := 0x82 }
  | .tay => some { ra := true, wy := true, wps := 0x82 }
  | .tsx => some { wx := true, wps := 0x82 }
  | .txa => some { rx := true, wa := true, wps := 0x82 }
  | .tya => some { ry := true, wa := true, wps := 0x82 }
  | _ => none

/-- The table for an operation in an addressing mode: the operation's entry, plus the
index register the mode adds. -/
def Dep.forMode (o : Op) (mode : AddrMode) : Option Dep :=
  match Dep.forOp o with
  | none => none
  | some d =>
    let d := match mode with
      | .zeroX | .absX | .absXW | .indX => { d with rx := true }
      | .zeroY | .absY | .absYW | .indY | .indYW => { d with ry := true }
      | _ => d
    let len : UInt16 := match mode with
      | .none | .acc | .imp => 1
      | .imm | .rel | .zero | .zeroX | .zeroY | .indX | .indY | .indYW => 2
      | _ => 3
    some { d with len := len }

/-- The table for an opcode. -/
def depOf (op : UInt8) : Option Dep := Dep.forMode opTable[op.toNat]! addrModeTable[op.toNat]!

/-- The interrupt sequence pushes the whole status byte and sets I. -/
def Dep.irq : Dep := { rps := 0xFF, wps := 0x04 }

/-- An operation in an addressing mode, after its opcode byte. -/
def Cpu.bodyOf (o : Op) (mode : AddrMode) : Prog Unit := do
  let operand ← Cpu.fetchOperand mode
  Cpu.execOp o mode operand

/-- The instruction after its opcode byte. -/
def Cpu.body (op : UInt8) : Prog Unit := Cpu.bodyOf opTable[op.toNat]! addrModeTable[op.toNat]!

end NES
