#!/usr/bin/env python3
"""Replay an FM2 movie headlessly on Mesen 2 and dump RAM after every frame.

    scripts/mesen_replay.py path/to/Mesen rom/smb.nes movie.fm2 --frames 2000 --out ram.npy

Row k of the output is the 2 KB of console RAM after movie frame k + SKIP. Mesen ends a
frame after the game's NMI handler has finished, so each row is the state after one whole
run of the handler: the granularity `nes-replay` prints.

Start-up alignment: the movie was recorded on FCEUX, whose first frames after power-on
are timed differently. Dropping the first SKIP = 1 (blank) movie frame is the alignment
under which HappyLee's 1715M run stays in sync: it reaches 1-2 on movie frame 1943 and
finishes 8-4 on frame 17866. The whole movie takes about a minute.

Getting Mesen: download Mesen_<version>_Linux_x64.zip from
https://github.com/SourMesen/Mesen2/releases and unzip it. Two things it needs to run
without a display:
  * a `settings.json` next to the executable (this script writes `{}` if there is none);
    without one Mesen opens its first-run window instead of the test runner;
  * DOTNET_SYSTEM_GLOBALIZATION_INVARIANT=1 (set here); otherwise the system C++ library
    is loaded first and Mesen's core aborts with std::bad_cast.
"""
import argparse
import os
import subprocess
import tempfile

import numpy as np

SKIP = 1

LUA = r"""
local f = %d
local names = {"right", "left", "down", "up", "start", "select", "b", "a"}
emu.addEventCallback(function()
  local v = inp[f + 1] or 0
  local t = {}
  for i = 1, 8 do t[names[i]] = (v & (1 << (i - 1))) ~= 0 end
  emu.setInput(t, 0)
end, emu.eventType.inputPolled)
emu.addEventCallback(function()
  local t = {}
  for a = 0, 0x7FF do t[#t + 1] = string.format("%%02x", emu.read(a, emu.memType.nesInternalRam)) end
  print("RAM " .. f .. " " .. table.concat(t))
  f = f + 1
  if f >= %d then emu.stop(0) end
end, emu.eventType.endFrame)
"""


def read_fm2(path):
    """One button byte per movie frame: Right in bit 0, then L, D, U, Start, Select, B, A."""
    frames = []
    for line in open(path):
        if line.startswith("|"):
            pad = line.split("|")[2]
            frames.append(sum(1 << i for i, c in enumerate(pad) if c not in ". "))
    return frames


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("mesen")
    p.add_argument("rom")
    p.add_argument("fm2")
    p.add_argument("--frames", type=int, help="stop before this movie frame (default: whole movie)")
    p.add_argument("--out", required=True, help="per-frame RAM trace (.npy, frames x 2048)")
    args = p.parse_args()

    inputs = read_fm2(args.fm2)
    end = args.frames if args.frames is not None else len(inputs)
    settings = os.path.join(os.path.dirname(os.path.abspath(args.mesen)), "settings.json")
    if not os.path.exists(settings):
        open(settings, "w").write("{}")
    with tempfile.NamedTemporaryFile("w", suffix=".lua", delete=False) as lua:
        lua.write("local inp = {" + ",".join(map(str, inputs)) + "}\n" + LUA % (SKIP, end))
    env = dict(os.environ, DOTNET_SYSTEM_GLOBALIZATION_INVARIANT="1")
    out = subprocess.run([args.mesen, "--testRunner", lua.name, args.rom],
                         env=env, capture_output=True, text=True)
    os.unlink(lua.name)
    rows = [bytes.fromhex(line.split()[2]) for line in out.stdout.splitlines() if line.startswith("RAM ")]
    if not rows:
        raise SystemExit(f"Mesen produced no frames (exit {out.returncode}):\n{out.stdout[-2000:]}{out.stderr[-2000:]}")
    np.save(args.out, np.frombuffer(b"".join(rows), dtype=np.uint8).reshape(-1, 0x800))
    print(f"wrote {len(rows)} frames to {args.out}")


if __name__ == "__main__":
    main()
