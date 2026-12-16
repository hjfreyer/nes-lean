module

public import NES.Spec.State

@[expose] public section

/-!
# Opcode tables

Generated from `opTable` and `addrMode` in `NesCpu.cpp` (`scripts/gen_mesen_optable.py`).
The names are Mesen's: `cpa` is CMP, `aac`, `asr`, `atx`, `axs`, `isb` and friends are its
names for the unofficial opcodes, and `hlt` is the opcodes that jam the CPU.
-/

namespace NES

inductive Op where
  | aac | adc | and | ane | arr | aslAcc | aslMemory | asr | atx | axs | bcc | bcs
  | beq | bit | bmi | bne | bpl | brk | bvc | bvs | clc | cld | cli | clv
  | cpa | cpx | cpy | dcp | dec | dex | dey | eor | hlt | inc | inx | iny
  | isb | jmpAbs | jmpInd | jsr | las | lax | lda | ldx | ldy | lsrAcc | lsrMemory | nop
  | ora | pha | php | pla | plp | rla | rolAcc | rolMemory | rorAcc | rorMemory | rra | rti
  | rts | sax | sbc | sec | sed | sei | shaa | shaz | shx | shy | slo | sre
  | sta | stx | sty | tas | tax | tay | tsx | txa | txs | tya
  deriving DecidableEq, Repr, Inhabited

def opTable : Array Op := #[
  .brk, .ora, .hlt, .slo, .nop, .ora, .aslMemory, .slo, .php, .ora, .aslAcc, .aac, .nop, .ora, .aslMemory, .slo,
  .bpl, .ora, .hlt, .slo, .nop, .ora, .aslMemory, .slo, .clc, .ora, .nop, .slo, .nop, .ora, .aslMemory, .slo,
  .jsr, .and, .hlt, .rla, .bit, .and, .rolMemory, .rla, .plp, .and, .rolAcc, .aac, .bit, .and, .rolMemory, .rla,
  .bmi, .and, .hlt, .rla, .nop, .and, .rolMemory, .rla, .sec, .and, .nop, .rla, .nop, .and, .rolMemory, .rla,
  .rti, .eor, .hlt, .sre, .nop, .eor, .lsrMemory, .sre, .pha, .eor, .lsrAcc, .asr, .jmpAbs, .eor, .lsrMemory, .sre,
  .bvc, .eor, .hlt, .sre, .nop, .eor, .lsrMemory, .sre, .cli, .eor, .nop, .sre, .nop, .eor, .lsrMemory, .sre,
  .rts, .adc, .hlt, .rra, .nop, .adc, .rorMemory, .rra, .pla, .adc, .rorAcc, .arr, .jmpInd, .adc, .rorMemory, .rra,
  .bvs, .adc, .hlt, .rra, .nop, .adc, .rorMemory, .rra, .sei, .adc, .nop, .rra, .nop, .adc, .rorMemory, .rra,
  .nop, .sta, .nop, .sax, .sty, .sta, .stx, .sax, .dey, .nop, .txa, .ane, .sty, .sta, .stx, .sax,
  .bcc, .sta, .hlt, .shaz, .sty, .sta, .stx, .sax, .tya, .sta, .txs, .tas, .shy, .sta, .shx, .shaa,
  .ldy, .lda, .ldx, .lax, .ldy, .lda, .ldx, .lax, .tay, .lda, .tax, .atx, .ldy, .lda, .ldx, .lax,
  .bcs, .lda, .hlt, .lax, .ldy, .lda, .ldx, .lax, .clv, .lda, .tsx, .las, .ldy, .lda, .ldx, .lax,
  .cpy, .cpa, .nop, .dcp, .cpy, .cpa, .dec, .dcp, .iny, .cpa, .dex, .axs, .cpy, .cpa, .dec, .dcp,
  .bne, .cpa, .hlt, .dcp, .nop, .cpa, .dec, .dcp, .cld, .cpa, .nop, .dcp, .nop, .cpa, .dec, .dcp,
  .cpx, .sbc, .nop, .isb, .cpx, .sbc, .inc, .isb, .inx, .sbc, .nop, .sbc, .cpx, .sbc, .inc, .isb,
  .beq, .sbc, .hlt, .isb, .nop, .sbc, .inc, .isb, .sed, .sbc, .nop, .isb, .nop, .sbc, .inc, .isb]

def addrModeTable : Array AddrMode := #[
  .imp, .indX, .none, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .acc, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW,
  .other, .indX, .none, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .acc, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW,
  .imp, .indX, .none, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .acc, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW,
  .imp, .indX, .none, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .acc, .imm, .ind, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW,
  .imm, .indX, .imm, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .imp, .imm, .abs, .abs, .abs, .abs,
  .rel, .indYW, .none, .other, .zeroX, .zeroX, .zeroY, .zeroY, .imp, .absYW, .imp, .other, .other, .absXW, .other, .other,
  .imm, .indX, .imm, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .imp, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indY, .zeroX, .zeroX, .zeroY, .zeroY, .imp, .absY, .imp, .absY, .absX, .absX, .absY, .absY,
  .imm, .indX, .imm, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .imp, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW,
  .imm, .indX, .imm, .indX, .zero, .zero, .zero, .zero, .imp, .imm, .imp, .imm, .abs, .abs, .abs, .abs,
  .rel, .indY, .none, .indYW, .zeroX, .zeroX, .zeroX, .zeroX, .imp, .absY, .imp, .absYW, .absX, .absX, .absXW, .absXW]

end NES
