#!/usr/bin/env python3
"""Writes NES/Proof/Rules.lean: one rule per opcode of the bare machine.

The rules for the regular opcode families (loads, logic, compares, stores, transfers)
are generated from the tables below. `rules_header.lean` holds what comes before them
and `rules_extra.lean` the hand-written rules and the `step_rules` tactic.

Run from the repository root: python3 scripts/gen_rules.py
"""
import sys

OUT = []
def emit(s): OUT.append(s)

B1 = "(busByte ram k (pc + 1))"
B2 = "(busByte ram k (pc + 1 + 1))"
ABS = f"(absAddr {B1} {B2})"

def rule(name, doc, op, nbytes, extra_hyps, rhs, pre="", facts=""):
    hs = f"(hop : busByte ram k pc = {op:#04x}) (h0 : pc ≥ 0x8000)"
    fs = "hop, h0"
    if nbytes >= 2:
        hs += " (h1 : pc + 1 ≥ 0x8000)"; fs += ", h1"
    if nbytes >= 3:
        hs += " (h2 : pc + 1 + 1 ≥ 0x8000)"; fs += ", h2"
    emit(f"/-- `{doc}` -/")
    emit(f"@[nes_rule] theorem Rule.{name} {hs}{extra_hyps}\n    (hI : ps &&& PSFlags.interrupt ≠ 0) :")
    emit(f"    (B a x y sp pc ps ram bus port hw).step k =\n      {rhs} := by")
    if pre: emit(pre)
    emit(f"  op_rule [{fs}, hI{facts}]\n")

def some(a="a", x="x", y="y", sp="sp", pc="pc + 1", ps="ps", ram="ram", bus="bus", port="port", ticks=""):
    return f"some (B ({a}) ({x}) ({y}) ({sp}) ({pc}) ({ps}) ({ram}) ({bus})\n        ({port}) (hw.run [{ticks}]))"

# ---------------------------------------------------------------- implied, two cycles
IMPLIED = [
    ("tax", 0xAA, dict(x="a", ps="Cpu.znClear ps a")),
    ("tay", 0xA8, dict(y="a", ps="Cpu.znClear ps a")),
    ("txa", 0x8A, dict(a="x", ps="Cpu.znClear ps x")),
    ("tya", 0x98, dict(a="y", ps="Cpu.znClear ps y")),
    ("tsx", 0xBA, dict(x="sp", ps="Cpu.znClear ps sp")),
    ("txs", 0x9A, dict(sp="x")),
    ("inx", 0xE8, dict(x="x + 1", ps="Cpu.znClear ps (x + 1)")),
    ("iny", 0xC8, dict(y="y + 1", ps="Cpu.znClear ps (y + 1)")),
    ("dex", 0xCA, dict(x="x - 1", ps="Cpu.znClear ps (x - 1)")),
    ("dey", 0x88, dict(y="y - 1", ps="Cpu.znClear ps (y - 1)")),
    ("clc", 0x18, dict(ps="ps &&& ~~~PSFlags.carry")),
    ("sec", 0x38, dict(ps="ps ||| PSFlags.carry")),
    ("nop", 0xEA, dict()),
    ("lsrA", 0x4A, dict(a="a >>> 1", ps="lsrPS ps a")),
    ("aslA", 0x0A, dict(a="a <<< 1", ps="aslPS ps a")),
    ("rolA", 0x2A, dict(a="rolVal ps a", ps="rolPS ps a")),
    ("rorA", 0x6A, dict(a="rorVal ps a", ps="rorPS ps a")),
]
def gen_implied():
    emit("/-! ## One byte, two cycles -/\n")
    for name, op, eff in IMPLIED:
        doc = {"lsrA": "lsr a", "aslA": "asl a", "rolA": "rol a", "rorA": "ror a"}.get(name, name)
        rule(name, doc, op, 2, "",
             some(bus=B1, port="port.tick.tick", ticks=".R, .R", **eff),
             facts=", lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal")

# ---------------------------------------------------------------- operations that read a value
# name -> (register effects as a function of the value read, written V)
READ = {
    "lda": dict(a="V", ps="Cpu.znClear ps (V)"),
    "ldx": dict(x="V", ps="Cpu.znClear ps (V)"),
    "ldy": dict(y="V", ps="Cpu.znClear ps (V)"),
    "ora": dict(a="a ||| V", ps="Cpu.znClear ps (a ||| V)"),
    "and": dict(a="a &&& V", ps="Cpu.znClear ps (a &&& V)"),
    "eor": dict(a="a ^^^ V", ps="Cpu.znClear ps (a ^^^ V)"),
    "cmp": dict(ps="Cpu.cmpFlags ps a (V)"),
    "cpx": dict(ps="Cpu.cmpFlags ps x (V)"),
    "cpy": dict(ps="Cpu.cmpFlags ps y (V)"),
    "adc": dict(a="Cpu.adcA ps a (V)", ps="Cpu.adcPS ps a (V)"),
    "sbc": dict(a="Cpu.adcA ps a ((V) ^^^ 0xFF)", ps="Cpu.adcPS ps a ((V) ^^^ 0xFF)"),
}
READ_OPS = {
    "lda": dict(imm=0xA9, zp=0xA5, abs=0xAD, absX=0xBD, absY=0xB9),
    "ldx": dict(imm=0xA2, zp=0xA6, abs=0xAE, absY=0xBE),
    "ldy": dict(imm=0xA0, zp=0xA4, abs=0xAC, absX=0xBC),
    "ora": dict(imm=0x09, zp=0x05, abs=0x0D, absX=0x1D, absY=0x19),
    "and": dict(imm=0x29, zp=0x25, abs=0x2D, absX=0x3D, absY=0x39),
    "eor": dict(imm=0x49, zp=0x45, abs=0x4D, absX=0x5D, absY=0x59),
    "cmp": dict(imm=0xC9, zp=0xC5, abs=0xCD, absX=0xDD, absY=0xD9),
    "cpx": dict(imm=0xE0, zp=0xE4, abs=0xEC),
    "cpy": dict(imm=0xC0, zp=0xC4, abs=0xCC),
    "adc": dict(imm=0x69, zp=0x65, abs=0x6D, absX=0x7D, absY=0x79),
    "sbc": dict(imm=0xE9, zp=0xE5, abs=0xED, absX=0xFD, absY=0xF9),
}
MODE_DOC = dict(imm="#v", zp="zp", abs="abs", absX="abs,x", absY="abs,y")
P3 = "port.tick.tick.tick"

def addr_of(mode):
    return {"abs": ABS, "absX": f"({ABS} + x.toUInt16)", "absY": f"({ABS} + y.toUInt16)"}[mode]

def gen_read():
    emit("/-! ## Loads, logic, compares and sums -/\n")
    for opn, modes in READ_OPS.items():
        for mode, op in modes.items():
            eff = READ[opn]
            if mode == "imm":
                V = B1
                e = {k_: v.replace("V", V) for k_, v in eff.items()}
                rule(f"{opn}Imm", f"{opn} #v", op, 2, "",
                     some(pc="pc + 1 + 1", bus=V, port="port.tick.tick", ticks=".R, .R", **e),
                     facts=", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS")
            elif mode == "zp":
                V = f"ram[{B1}.toNat]!"
                e = {k_: v.replace("V", V) for k_, v in eff.items()}
                rule(f"{opn}Zp", f"{opn} zp", op, 2, "",
                     some(pc="pc + 1 + 1", bus=V, port=P3, ticks=".R, .R, .R", **e),
                     facts=", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx")
            else:
                A = addr_of(mode)
                V = f"Mem.rval k {A} ram {B2} {P3}"
                e = {k_: v.replace("V", V) for k_, v in eff.items()}
                hyps = f"\n    (hr : Mem.canRead {A} port)"
                pre = "  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))"
                facts = ", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3"
                if mode != "abs":
                    hyps += f"\n    (hnc : {A} &&& 0xFF00 = {ABS} &&& 0xFF00)"
                    facts += ", hnc"
                rule(f"{opn}{mode[0].upper()}{mode[1:]}", f"{opn} {MODE_DOC[mode]}", op, 3, hyps,
                     some(pc="pc + 1 + 1 + 1", bus=V, port=f"Mem.rport {A} {B2} {P3}",
                          ticks=f".R, .R, .R, Mem.rtick {A}", **e),
                     pre=pre, facts=facts)

# ---------------------------------------------------------------- stores
STORE_OPS = {
    "sta": ("a", dict(zp=0x85, abs=0x8D, absX=0x9D, absY=0x99)),
    "stx": ("x", dict(zp=0x86, abs=0x8E)),
    "sty": ("y", dict(zp=0x84, abs=0x8C)),
}
def gen_store():
    emit("/-! ## Stores -/\n")
    for opn, (reg, modes) in STORE_OPS.items():
        for mode, op in modes.items():
            if mode == "zp":
                rule(f"{opn}Zp", f"{opn} zp", op, 2, "",
                     some(pc="pc + 1 + 1", ram=f"ram.set! {B1}.toNat {reg}", bus=reg, port=P3, ticks=".R, .R, .W"),
                     facts=", zp_lt, zp_idx")
            elif mode == "abs":
                A = ABS
                rule(f"{opn}Abs", f"{opn} abs", op, 3, f"\n    (hw' : Mem.canWrite {A} port)",
                     some(pc="pc + 1 + 1 + 1", ram=f"Mem.wram {A} {reg} ram", bus=reg,
                          port=f"Mem.wport {A} {reg} {P3}", ticks=f".R, .R, .R, Mem.wtick {A} {reg}"),
                     pre="  have h3 := Mem.canWrite_tick (Mem.canWrite_tick (Mem.canWrite_tick hw'))", facts=", h3")
            else:
                # indexed stores always read the address first; here only for RAM
                A = addr_of(mode)
                P4 = P3 + ".tick"
                rule(f"{opn}{mode[0].upper()}{mode[1:]}", f"{opn} {MODE_DOC[mode]}` to RAM, no page crossed", op, 3,
                     f"\n    (hram : {A} < 0x2000)\n    (hnc : {A} &&& 0xFF00 = {ABS} &&& 0xFF00)",
                     some(pc="pc + 1 + 1 + 1", ram=f"ram.set! ({A} &&& 0x07FF).toNat {reg}", bus=reg,
                          port=P4 + ".tick", ticks=".R, .R, .R, .R, .W"),
                     facts=", hram, hnc")

# ---------------------------------------------------------------- zp,x and (zp),y
ZPX_READ = dict(lda=0xB5, ldy=0xB4, ora=0x15, eor=0x55, cmp=0xD5, adc=0x75, sbc=0xF5)
ZPX_READ["and"] = 0x35
ZPX_STORE = dict(sta=("a", 0x95), sty=("y", 0x94))
INDY_READ = dict(lda=0xB1, ora=0x11, eor=0x51, cmp=0xD1, adc=0x71, sbc=0xF1)
INDY_READ["and"] = 0x31
P4 = P3 + ".tick"

def gen_indexed_zp():
    emit("/-! ## Zero page indexed by X, and indirect indexed by Y (RAM only) -/\n")
    for opn, op in ZPX_READ.items():
        V = f"ram[({B1} + x).toNat]!"
        e = {k_: v.replace("V", V) for k_, v in READ[opn].items()}
        rule(f"{opn}ZpX", f"{opn} zp,x", op, 2, "",
             some(pc="pc + 1 + 1", bus=V, port=P4, ticks=".R, .R, .R, .R", **e),
             facts=", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx")
    for opn, (reg, op) in ZPX_STORE.items():
        rule(f"{opn}ZpX", f"{opn} zp,x", op, 2, "",
             some(pc="pc + 1 + 1", ram=f"ram.set! ({B1} + x).toNat {reg}", bus=reg, port=P4, ticks=".R, .R, .R, .W"),
             facts=", zp_lt, zp_idx, mod256_idx")
    PTR = f"(ram[{B1}.toNat]!.toUInt16 ||| ram[{B1}.toNat + 1]!.toUInt16 <<< 8)"
    A = f"({PTR} + y.toUInt16)"
    V = f"ram[({A} &&& (0x07FF : UInt16)).toNat]!"
    base = (f"\n    (hz : ¬ {B1} = 0xFF)\n    (hram : {A} < 0x2000)")
    for opn, op in INDY_READ.items():
        e = {k_: v.replace("V", V) for k_, v in READ[opn].items()}
        rule(f"{opn}IndY", f"{opn} (zp),y` from RAM, no page crossed", op, 2,
             base + f"\n    (hnc : {A} &&& (0xFF00 : UInt16) = {PTR} &&& (0xFF00 : UInt16))",
             some(pc="pc + 1 + 1", bus=V, port=P4 + ".tick", ticks=".R, .R, .R, .R, .R", **e),
             facts=", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc")
        rule(f"{opn}IndYCross", f"{opn} (zp),y` from RAM, a page crossed", op, 2,
             base + f"\n    (hnc : ¬ {A} &&& (0xFF00 : UInt16) = {PTR} &&& (0xFF00 : UInt16))"
                  + f"\n    (hd : {A} - 256 < 0x2000)",
             some(pc="pc + 1 + 1", bus=V, port=P4 + ".tick.tick", ticks=".R, .R, .R, .R, .R, .R", **e),
             facts=", Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd")

HEADER = open("scripts/rules_header.lean").read()
def main():
    gen_implied(); gen_read(); gen_store(); gen_indexed_zp()
    extra = open("scripts/rules_extra.lean").read()
    open("NES/Proof/Rules.lean", "w").write(HEADER + "\n" + "\n".join(OUT) + "\n" + extra + "\nend NES\n")
main()

# ---------------------------------------------------------------- decoded instructions
# NES/Proof/Asm.lean: every rule's right-hand side as a function of the machine, with the
# operand bytes as arguments, and the rule restated as "a step is this instruction".
import re

OPS_HEADER = '''import NES.Proof.Rules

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
'''

def hyp_names(hyps):
    names, depth, start = [], 0, None
    for i, c in enumerate(hyps):
        if c == "(":
            if depth == 0: start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                names.append(hyps[start + 1:i].split(":")[0].strip())
    return names

def gen_ops(rules_text):
    out = [OPS_HEADER]
    pat = re.compile(r"/-- ((?:(?!-/).)*?) -/\n@\[nes_rule\] theorem Rule\.(\w+) (.*?) :\n\s+\(B a x y sp pc ps ram bus port hw\)\.step k =\n\s+some \((B .*?)\) := by", re.S)
    n = 0
    for doc, name, hyps, rhs in pat.findall(rules_text):
        n += 1
        body = rhs.replace(B2, "o2").replace(B1, "o1")
        assert "busByte" not in body, name
        params, args = "", ""
        if re.search(r"\bk\b", body): params += " (k : Cartridge)"; args += " k"
        if re.search(r"\bo1\b", body): params += " (o1 : UInt8)"; args += f" {B1}"
        if re.search(r"\bo2\b", body):
            params += " (o2 : UInt8)"
            args += f" {B2}"
        out.append(f"/-- {doc} -/")
        out.append(f"def Asm.{name}{params} : Bare → Bare\n  | ⟨⟨a, x, y, sp, pc, ps⟩, ram, bus, port, hw⟩ =>\n    {body}\n")
        out.append(f"theorem Asm.{name}_step {hyps} :\n    (B a x y sp pc ps ram bus port hw).step k =\n"
                   f"      some (Asm.{name}{args} (B a x y sp pc ps ram bus port hw)) :=\n"
                   f"  Rule.{name} k a x y sp pc ps ram bus port hw {' '.join(hyp_names(hyps))}\n")
    assert n == rules_text.count("@[nes_rule] theorem"), (n, rules_text.count("@[nes_rule] theorem"))
    open("NES/Proof/Asm.lean", "w").write("\n".join(out) + "\nend NES\n")

gen_ops(open("NES/Proof/Rules.lean").read())
