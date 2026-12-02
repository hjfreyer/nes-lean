#!/usr/bin/env python3
"""Regenerate NES/Spec/OpTable.lean from Mesen's NesCpu.cpp.

    scripts/gen_mesen_optable.py

Run from the repository root with the third_party/Mesen2 submodule checked out.
"""
import re

src = open('third_party/Mesen2/Core/NES/NesCpu.cpp').read()
ops = re.findall(r'&NesCpu::(\w+)', src.split('Func opTable[]')[1].split('};')[0])
modes = re.findall(r'M::(\w+)', src.split('NesAddrMode addrMode[]')[1].split('};')[0])


def lower_first(n):
    n = n.replace('_', '')
    return n[0].lower() + n[1:]


uniq = sorted(set(ops))
names = [n.lower() if '_' not in n else n.split('_')[0].lower() + n.split('_')[1] for n in uniq]
m = dict(zip(uniq, names))
out = []
out.append("import NES.Spec.State\n\n/-!\n# Opcode tables\n\nGenerated from `opTable` and `addrMode` in `NesCpu.cpp` (`scripts/gen_mesen_optable.py`).\nThe names are Mesen's: `cpa` is CMP, `aac`, `asr`, `atx`, `axs`, `isb` and friends are its\nnames for the unofficial opcodes, and `hlt` is the opcodes that jam the CPU.\n-/\n\nnamespace NES\n")
out.append("inductive Op where\n  | " + "\n  | ".join(" | ".join(names[i:i + 12]) for i in range(0, len(names), 12)) + "\n  deriving DecidableEq, Repr, Inhabited\n")
out.append("def opTable : Array Op := #[")
for r in range(16):
    out.append("  " + ", ".join("." + m[o] for o in ops[r * 16:r * 16 + 16]) + ("," if r < 15 else "]"))
out.append("\ndef addrModeTable : Array AddrMode := #[")
for r in range(16):
    out.append("  " + ", ".join("." + lower_first(o) for o in modes[r * 16:r * 16 + 16]) + ("," if r < 15 else "]"))
out.append("\nend NES\n")
open('NES/Spec/OpTable.lean', 'w').write("\n".join(out))
