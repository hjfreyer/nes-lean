#!/usr/bin/env python3
"""Write NES/Proof/DepTable.lean: one theorem per (operation, addressing mode) pair that occurs
in the opcode table and that the analyser's dependency table covers, and the theorem that
puts them together for every opcode byte."""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
src = (root / "NES" / "OpTable.lean").read_text()

def table(name):
    m = re.search(r"def %s : Array \w+ := #\[(.*?)\]" % name, src, re.S)
    return [t.strip().lstrip(".") for t in m.group(1).split(",") if t.strip()]

ops, modes = table("opTable"), table("addrModeTable")
assert len(ops) == 256 and len(modes) == 256

abs_src = (root / "NES" / "Dep.lean").read_text()
m = re.search(r"def Dep.forOp : Op → Option Dep\n(.*?)\n  \| _ => none", abs_src, re.S)
covered = set()
for line in m.group(1).splitlines():
    lhs = line.split("=>")[0]
    covered |= set(re.findall(r"\.(\w+)", lhs))

pairs = []
for o, md in zip(ops, modes):
    if o in covered and (o, md) not in pairs:
        pairs.append((o, md))

out = ['import NES.Proof.DepSound', '',
       '/-! # The dependency table, opcode by opcode', '',
       'Written by `scripts/gen_dep.py`. -/', '',
       '-- One proof at a time: checked side by side, the proofs need more threads than a small\n'
       '-- build machine gives.',
       'set_option Elab.async false', '', 'namespace NES', '']
for o, md in pairs:
    out.append(f"theorem Dep.good_{o}_{md} : ∀ d, Dep.forMode .{o} .{md} = some d → d.Good (Cpu.bodyOf .{o} .{md}) := by dep_good")
out.append('')
out.append('/-- The table is right at opcode `n`. -/')
out.append('def Dep.GoodAt (n : Nat) : Prop := ∀ d, depOf (UInt8.ofNat n) = some d → d.Good (Cpu.body (UInt8.ofNat n))')
out.append('')
for i, (o, md) in enumerate(zip(ops, modes)):
    out.append(f"theorem Dep.at_{i} : Dep.GoodAt {i} := by")
    out.append(f"  intro d h")
    out.append(f"  have ho : opTable[(UInt8.ofNat {i}).toNat]! = .{o} := by decide +kernel")
    out.append(f"  have hm : addrModeTable[(UInt8.ofNat {i}).toNat]! = .{md} := by decide +kernel")
    out.append(f"  rw [depOf, ho, hm] at h")
    if o in covered:
        out.append(f"  rw [Cpu.body, ho, hm]")
        out.append(f"  exact Dep.good_{o}_{md} d h")
    else:
        out.append(f"  exact nomatch h")
out.append('')
for k in range(16):
    out.append(f"theorem Dep.row_{k} (n : Nat) (h1 : {16*k} ≤ n) (h2 : n < {16*k+16}) : Dep.GoodAt n := by")
    out.append(f"  have e : n = {16*k} + (n - {16*k}) := by omega")
    out.append(f"  have h3 : n - {16*k} < 16 := by omega")
    out.append(f"  rw [e]")
    out.append(f"  generalize n - {16*k} = m at h3")
    out.append(f"  match m, h3 with")
    for j in range(16):
        out.append(f"  | {j}, _ => exact Dep.at_{16*k+j}")
    out.append(f"  | m + 16, h => exact absurd h (by omega)")
out.append('')
out.append('/-- The table is right for every opcode it covers. -/')
out.append('theorem depOf_good (op : UInt8) : ∀ d, depOf op = some d → d.Good (Cpu.body op) := by')
out.append('  have h : op = UInt8.ofNat op.toNat := by simp')
out.append('  rw [h]')
out.append('  have hlt := op.toNat_lt')
out.append('  generalize op.toNat = n at hlt')
out.append('  show Dep.GoodAt n')
for k in range(15):
    out.append(f"  by_cases h{k} : n < {16*k+16}")
    out.append(f"  · exact Dep.row_{k} n (by omega) h{k}")
out.append(f"  exact Dep.row_15 n (by omega) (by omega)")
out.append('')
out.append('end NES')
(root / "NES" / "DepTable.lean").write_text("\n".join(out) + "\n")
print(len(pairs), "pairs")
