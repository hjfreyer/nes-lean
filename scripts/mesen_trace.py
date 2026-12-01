#!/usr/bin/env python3
"""Trace Mesen 2 instruction by instruction, to diff against `nes-replay --trace`.

    scripts/mesen_trace.py path/to/Mesen rom/smb.nes movie.fm2 COUNT > mesen.txt
    .lake/build/bin/nes-replay --trace rom/smb.nes movie.fm2 COUNT 2 > lean.txt
    cmp mesen.txt lean.txt

One line before each instruction: CPU cycle count, PC, A, X, Y, SP, P, then the PPU's
scanline, dot and frame number. Mesen stops a little after COUNT instructions, so compare
the first COUNT lines. Inputs are fed the same way as in `mesen_replay.py`.
"""
import os
import subprocess
import sys
import tempfile

from mesen_replay import SKIP, read_fm2

LUA = r"""
local f = %d
local n = 0
local limit = %d
local names = {"right", "left", "down", "up", "start", "select", "b", "a"}
emu.addEventCallback(function()
  local v = inp[f + 1] or 0
  local t = {}
  for i = 1, 8 do t[names[i]] = (v & (1 << (i - 1))) ~= 0 end
  emu.setInput(t, 0)
end, emu.eventType.inputPolled)
emu.addEventCallback(function() f = f + 1 end, emu.eventType.endFrame)
emu.addMemoryCallback(function()
  if n >= limit then return end
  local s = emu.getState()
  print(string.format("T %%d %%d %%d %%d %%d %%d %%d %%d %%d %%d", s["cpu.cycleCount"], s["cpu.pc"],
    s["cpu.a"], s["cpu.x"], s["cpu.y"], s["cpu.sp"], s["cpu.ps"], s["ppu.scanline"], s["ppu.cycle"],
    s["ppu.frameCount"]))
  n = n + 1
  if n >= limit then emu.stop(0) end
end, emu.callbackType.exec, 0, 0xFFFF)
"""


def main():
    mesen, rom, fm2, count = sys.argv[1:5]
    inputs = read_fm2(fm2)
    with tempfile.NamedTemporaryFile("w", suffix=".lua", delete=False) as lua:
        lua.write("local inp = {" + ",".join(map(str, inputs)) + "}\n" + LUA % (SKIP, int(count)))
    env = dict(os.environ, DOTNET_SYSTEM_GLOBALIZATION_INVARIANT="1")
    out = subprocess.run([mesen, "--testRunner", lua.name, rom], env=env, capture_output=True, text=True)
    os.unlink(lua.name)
    for line in out.stdout.splitlines():
        if line.startswith("T "):
            print(line[2:])


if __name__ == "__main__":
    main()
