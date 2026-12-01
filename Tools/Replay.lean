import NES

/-!
Replays an FM2 movie on the Lean port of Mesen and prints the console RAM after every
frame, in the format of `scripts/mesen_replay.py`, so the two can be compared.

Usage: `nes-replay ROM MOVIE.fm2 [FRAMES [SKIP]]`
       `nes-replay --trace ROM MOVIE.fm2 COUNT SKIP`

SKIP is how many movie lines are used up before the second frame's controller sample.
`scripts/mesen_replay.py` and `scripts/mesen_trace.py` correspond to SKIP = 2. The second
form prints one line before each of the first COUNT instructions instead.
-/

open NES

/-- FM2 lists the buttons as RLDUTSBA; the pad shifts them out as A B Select Start U D L R. -/
def parsePad (s : String) : UInt8 := Id.run do
  let mut v : UInt8 := 0
  let mut i := 0
  for c in s.toList do
    if i < 8 && c != '.' && c != ' ' then
      v := v ||| ((1 : UInt8) <<< (7 - i).toUInt8)
    i := i + 1
  return v

def parseFm2 (text : String) : Array Input := Id.run do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.startsWith "|" then
      let parts := line.splitOn "|"
      let cmd := (String.ofList ((parts.getD 1 "0").toList.filter Char.isDigit)).toNat!
      out := out.push {
        pad1 := parsePad (parts.getD 2 "")
        pad2 := parsePad (parts.getD 3 "")
        reset := cmd &&& 1 != 0
        power := cmd &&& 2 != 0 }
  -- FCEUX marks the first line of a movie that starts from power-on with a reset; the
  -- console is already freshly powered on, so nothing is pressed there
  if h : 0 < out.size then
    out := out.set 0 { out[0] with reset := false, power := false }
  return out

def hex2 (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[(b >>> 4).toNat]!, d[(b &&& 15).toNat]!]

/-- One line per instruction, in the format of `scripts/mesen_trace.lua`. -/
def traceLine (s : Console) : String :=
  s!"{s.cpu.cycleCount} {s.cpu.pc} {s.cpu.a} {s.cpu.x} {s.cpu.y} {s.cpu.sp} {s.cpu.ps} {s.ppu.scanline} {s.ppu.cycle} {s.ppu.frameCount}"

/-- Print the CPU and PPU position before each of the first `count` instructions. -/
def trace (cart : Cartridge) (inputs : List Input) (skip count : Nat) : IO Unit := do
  let mut s := Console.powerOn cart {} {} (inputs.headD {})
  let mut rest := inputs.drop skip
  let mut n := 0
  let out ← IO.getStdout
  while n < count do
    let polls := s.ctl.pollCounter
    let frame := s.ppu.frameCount
    s := { s with ctl := { s.ctl with next := rest.headD {} } }
    while s.ppu.frameCount == frame && n < count do
      out.putStrLn (traceLine s)
      s := (Cpu.exec s).2
      n := n + 1
    s := (Apu.endFrame s).2
    if s.ctl.pollCounter != polls then rest := rest.tail

/-- Replay the movie up to frame `start - 1`, then run `count` frames in which the buttons of
pad 1 in `mask` may be held or not, and report what is unknown after each. -/
def partialFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) (mask : UInt8) (forkPc joinPc : UInt16) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let choices := subsets mask
  let mut p : Partial := { c := s }
  let t0 ← IO.monoMsNow
  for f in [0:count] do
    match Partial.frameAny choices forkPc joinPc p with
    | none =>
      IO.println s!"frame +{f}: stuck"
      return 1
    | some q =>
      p := q
      let unk := (List.range 0x800).filter fun i => p.m.ram[i]! != 0
      IO.println s!"frame +{f}: level {p.c.mem.internalRam[0x75F]!}/{p.c.mem.internalRam[0x75C]!} unknown ram {unk} regs {p.m.a} {p.m.x} {p.m.y} {p.m.ps} {p.m.bus}, {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--partial", rom, movie, skip, start, count, mask, forkPc, joinPc] =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    partialFrom cart inputs skip.toNat! start.toNat! count.toNat! mask.toNat!.toUInt8 forkPc.toNat!.toUInt16 joinPc.toNat!.toUInt16
  | ["--trace", rom, movie, count, skip] =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    trace cart inputs skip.toNat! count.toNat!
    return 0
  | rom :: movie :: rest =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let frames := match rest with
      | n :: _ => n.toNat!
      | [] => inputs.length
    -- how many movie lines are used up before the second frame: 1 is Mesen's own movie
    -- playback, 2 is what `scripts/mesen_replay.py` does
    let skip := match rest with
      | _ :: k :: _ => k.toNat!
      | _ => 1
    let pw : PowerOn := {}
    let some cart := Cartridge.ofINes file pw
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    let mut s := Console.powerOn cart pw {} (inputs.headD {})
    let mut rest := inputs.drop skip
    let out ← IO.getStdout
    for f in [1:frames] do
      -- the frame that power-on leads into samples nothing; movie frame `f + 1` is
      -- sampled during frame `f + 1`
      let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
      s := s'
      rest := r
      let ram := s.mem.internalRam
      let mut line := s!"RAM {f} "
      for b in ram.data do
        line := line ++ hex2 b
      out.putStrLn line
    return 0
  | _ =>
    IO.eprintln "usage: nes-replay ROM MOVIE.fm2 [FRAMES [SKIP]]"
    return 2
