#!/usr/bin/env python3
"""Compare a RAM trace from Mesen with one from the Lean port, frame by frame.

    scripts/mesen_replay.py path/to/Mesen rom/smb.nes movie.fm2 --out mesen.npy
    .lake/build/bin/nes-replay rom/smb.nes movie.fm2 100000 2 > lean.txt
    scripts/mesen_compare.py mesen.npy lean.txt

Exits with status 1 if any frame differs.
"""
import sys

import numpy as np

mesen = np.load(sys.argv[1])
rows = [bytes.fromhex(line.split()[2]) for line in open(sys.argv[2]) if line.startswith("RAM ")]
lean = np.frombuffer(b"".join(rows), dtype=np.uint8).reshape(-1, 0x800)
n = min(len(mesen), len(lean))
bad = 0
for f in range(n):
    d = np.nonzero(mesen[f] != lean[f])[0]
    if len(d):
        bad += 1
        if bad <= 5:
            print(f"frame {f + 1} differs at {len(d)} addresses:",
                  [(hex(a), hex(mesen[f][a]), hex(lean[f][a])) for a in d[:8]])
print(f"compared {n} frames; {bad} differ")
sys.exit(1 if bad else 0)
