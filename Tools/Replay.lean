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
  s!"{s.cpu.cycleCount} {s.cpu.pc} {s.cpu.a.val} {s.cpu.x.val} {s.cpu.y.val} {s.cpu.sp} {s.cpu.ps.val} {s.ppu.scanline} {s.ppu.cycle} {s.ppu.frameCount}"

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

/-- Replay `start` frames of the movie, then run `count` frames in which the buttons of
pad 1 in `mask` are unknown, and report how many states and runs each frame takes. -/
def exploreFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) (mask : UInt8) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let inp : Input := { unk1 := mask }
  let mut states := [s]
  let t0 ← IO.monoMsNow
  for f in [0:count] do
    let mut next : List Console := []
    let mut runs := 0
    for st in states do
      let mut todo : List (List Bool) := [[]]
      while !todo.isEmpty do
        let script := todo.head!
        todo := todo.tail
        runs := runs + 1
        let r := Console.runFrame inp { st with script := script }
        if r.wantsAnswer then
          todo := (script ++ [false]) :: (script ++ [true]) :: todo
        else if let some why := r.stuck then
          IO.println s!"frame +{f}: stuck ({why}) at pc={r.cpu.pc} after decisions {script}"
          return 1
        else
          next := Console.merge r next
        if runs > 4096 then
          IO.println s!"frame +{f}: more than 4096 runs, last script {script}"
          return 1
    states := next
    let lv := states.map fun s => (s.mem.internalRam[0x75F]!, s.mem.ramUnk[0x75F]!, s.mem.internalRam[0x75C]!, s.mem.ramUnk[0x75C]!)
    let unk := states.map fun s => (s.mem.ramUnk.data.filter (· != 0)).size
    if (← IO.getEnv "DIFF").isSome then
      for t in states do
        let d := (List.range 0x800).filter fun i => t.mem.internalRam[i]! != states.head!.mem.internalRam[i]! || t.mem.ramUnk[i]! != states.head!.mem.ramUnk[i]!
        IO.println s!"  pc={t.cpu.pc} cyc={t.cpu.cycleCount} mc={t.cpu.masterClock} ppu={t.ppu.scanline}/{t.ppu.cycle} cpuEq={t.cpu == states.head!.cpu} ppuEq={t.ppu == states.head!.ppu} apuEq={t.apu == states.head!.apu} ctlEq={t.ctl == states.head!.ctl} ramdiff={d}"
    IO.println s!"frame +{f}: {states.length} states, {runs} runs, level {lv}, unknown bytes {unk}, {(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--explore", rom, movie, skip, start, count, mask] =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    exploreFrom cart inputs skip.toNat! start.toNat! count.toNat! mask.toNat!.toUInt8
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
