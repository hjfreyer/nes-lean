import NES.Proof.Hunt
import NES.Proof.AbsSearch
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
  s!"{s.cpu.cycleCount} {s.regs.pc} {s.regs.a} {s.regs.x} {s.regs.y} {s.regs.sp} {s.regs.ps} {s.ppu.scanline} {s.ppu.cycle} {s.ppu.frameCount}"

/-- Print the CPU and PPU position before each of the first `count` instructions. -/
def trace (cart : Cartridge) (inputs : List Input) (skip count : Nat) : IO Unit := do
  let mut s := Console.powerOn cart {} {} (inputs.headD {})
  let mut rest := inputs.drop skip
  let mut n := 0
  let out ← IO.getStdout
  while n < count do
    let polls := s.ctl.pollCounter
    let frame := s.ppu.frameCount
    s := { s with held := { s.held with next := rest.headD {} } }
    while s.ppu.frameCount == frame && n < count do
      out.putStrLn (traceLine s)
      s := (Cpu.exec s).2
      n := n + 1
    s := (liftHw Apu.endFrame s).2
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
      IO.println s!"frame +{f}: level {p.c.ram[0x75F]!}/{p.c.ram[0x75C]!} unknown ram {unk} regs {p.m.a} {p.m.x} {p.m.y} {p.m.ps} {p.m.bus}, {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
  return 0

/-- Run a program on the console and list the addresses it reads and writes. -/
def runLog {α} : Prog α → Console → List UInt16 → List UInt16 → α × Console × List UInt16 × List UInt16
  | .done a, c, rs, ws => (a, c, rs, ws)
  | .getRegs k, c, rs, ws =>
    runLog (k { a := c.regs.a, x := c.regs.x, y := c.regs.y, sp := c.regs.sp, pc := c.regs.pc, ps := c.regs.ps }) c rs ws
  | .setRegs r k, c, rs, ws =>
    let (_, c) := (Prog.setRegs r Prog.done).run c
    runLog (k ()) c rs ws
  | .read addr k, c, rs, ws => let (v, c) := Cpu.memoryRead addr c; runLog (k v) c (addr :: rs) ws
  | .write addr v k, c, rs, ws => let (_, c) := Cpu.memoryWrite addr v c; runLog (k ()) c rs (addr :: ws)
  | .cycle k, c, rs, ws => runLog (k c.cpu.cycleCount) c rs ws
  | .takeNmi k, c, rs, ws => let (b, c) := liftHw Cpu.pollNmi c; runLog (k b) c rs ws
  | .quirk q k, c, rs, ws => let (_, c) := (Prog.quirk q Prog.done).run c; runLog (k ()) c rs ws

/-- From frame `start`, for `count` frames of the movie, print each instruction that reads
or writes one of `watch`: frame, PC, whether it reads or writes, the address. -/
def watchFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) (watch : List UInt16) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  for f in [0:count] do
    let polls := s.ctl.pollCounter
    let frame := s.ppu.frameCount
    s := { s with held := { s.held with next := rest.headD {} } }
    for _ in [0:40000] do
      if s.ppu.frameCount != frame then break
      let pc := s.regs.pc
      let (_, c, rs, ws) := runLog Cpu.instr s [] []
      s := c
      for a in rs do
        if watch.contains a then IO.println s!"{start + f} {pc} R {a}"
      for a in ws do
        if watch.contains a then IO.println s!"{start + f} {pc} W {a}"
      if (liftHw Cpu.interruptDue s).1 then
        s := (Cpu.irq.run s).2
    s := (liftHw Apu.endFrame s).2
    if s.ctl.pollCounter != polls then rest := rest.tail
  return 0

/-- A stretch of `n` instructions starting at `pc` that is proved separately: afterwards
the RAM bytes `abs` and the stack bytes at offsets `lo..hi` from the stack pointer on
entry may differ between runs. -/
structure Stretch where
  pc : UInt16
  n : Nat
  abs : List Nat
  lo : Int
  hi : Int
  deriving Inhabited

def parseStretch (w : String) : Stretch :=
  match w.splitOn ":" with
  | [pc, n, abs, lo, hi] =>
    { pc := pc.toNat!.toUInt16, n := n.toNat!, abs := (abs.splitOn "+").filterMap String.toNat?,
      lo := lo.toInt!, hi := hi.toInt! }
  | _ => panic! "stretch: pc:n:addr+addr:lo:hi"

/-- From frame `start`, for `count` frames, run the checker of `NES.Proof.Blind` on every
instruction outside the given stretches, and say where it first refuses. -/
def blindFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) (ws : List Stretch) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let mut T : List Nat := []
  let mut big := 0
  for f in [0:count] do
    let polls := s.ctl.pollCounter
    let frame := s.ppu.frameCount
    let polls0 := s.held.polls
    s := { s with held := { s.held with next := rest.headD {} } }
    let mut fuel := 40000
    while fuel > 0 && s.ppu.frameCount == frame do
      match ws.find? (·.pc == s.regs.pc) with
      | some w =>
        let sp := s.regs.sp.toNat
        let lo : Int := if w.lo < -255 then -(sp : Int) else w.lo
        let stack := (List.range (w.hi - lo + 1).toNat).map fun (i : Nat) => (0x100 + (sp : Int) + lo + (i : Int)).toNat
        if !s.quiet cart || s.held.polls == polls0 then
          IO.println s!"frame {start + f}: the console is not quiet at {w.pc}"
          let c := s.hw.cpu
          IO.println s!"cart {decide (s.hw.cart = cart)} halt {c.needHalt} dmc {c.dmcDmaRunning} spr {c.spriteDmaTransfer} nmiFlag {c.nmiFlag} needNmi {c.needNmi} prevNeedNmi {c.prevNeedNmi} runIrq {c.runIrq} prevRunIrq {c.prevRunIrq} bytes {s.hw.apu.dmc.bytesRemaining} nmiOn {s.hw.ppu.control.nmiOnVerticalBlank} wp {s.hw.ctl.writePending} pad1 {s.held.pad1} next {s.held.next.pad1} pad2 {s.held.pad2} {s.held.next.pad2} polls {s.held.polls} {s.hw.ctl.pollCounter} {polls0} reset {s.held.resetPressed} {s.held.next.reset} power {s.held.powerPressed} {s.held.next.power}"
          return 1
        for _ in [0:w.n] do
          if s.ppu.frameCount != frame then
            IO.println s!"frame {start + f}: the frame ends inside the stretch at {w.pc}"
            return 1
          s := (Cpu.exec s).2
        T := (T ++ w.abs ++ stack).eraseDups
        fuel := fuel - w.n
      | none =>
        match Cpu.execB.chk s T with
        | some (_, s1, T1) => s := s1; T := T1
        | none =>
          IO.println s!"frame {start + f}: refused at pc {s.regs.pc}, differing bytes {T}"
          return 1
        fuel := fuel - 1
    s := (liftHw Apu.endFrame s).2
    if T.length > big then big := T.length
    if s.ctl.pollCounter != polls then rest := rest.tail
  IO.println s!"passed {count} frames; differing bytes at the end {T}; most at a frame end {big}"
  return 0

/-- From frame `start`, for `count` frames, list the program counters of instructions
that read one of the watched RAM cells. -/
def readsFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) (watch : List Nat) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let mut seen : List (UInt16 × Nat) := []
  for f in [0:count] do
    let polls := s.ctl.pollCounter
    let frame := s.ppu.frameCount
    s := { s with held := { s.held with next := rest.headD {} } }
    let mut fuel := 40000
    while fuel > 0 && s.ppu.frameCount == frame do
      let pc := s.regs.pc
      if (Cpu.execB.chk s watch).isNone && (Cpu.execB.chk s []).isSome then
        if !(seen.any (·.1 == pc)) then
          seen := (pc, start + f) :: seen
      s := (Cpu.exec s).2
      fuel := fuel - 1
    s := (liftHw Apu.endFrame s).2
    if s.ctl.pollCounter != polls then rest := rest.tail
  for (pc, f) in seen.reverse do
    IO.println s!"{pc} first at frame {f}"
  return 0

def hex (n : Nat) : String := String.mk (Nat.toDigits 16 n)

def NES.Abs.describe (A : Abs) : String :=
  let unk := (List.range 2048).filter fun i => A.tag[i]! != 0
  s!"pc {hex A.pc.toNat} sp {hex A.sp.toNat} a {hex A.a.v.toNat}{if A.a.s.isSome then "?" else ""} x {hex A.x.v.toNat}{if A.x.s.isSome then "?" else ""} y {hex A.y.v.toNat}{if A.y.s.isSome then "?" else ""} ps {hex A.ps.toNat} psU {hex A.psU.toNat} nmiOn {A.nmiOn} armed {A.armed} hot {A.hot} age {A.age} nmis {A.nmisMin} unknown {unk.map hex}"

/-- Try the analyser of `NES.Proof.Abs` from frame `start` for `count` handler runs. -/
def softFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let rom := cart.prgRom
  let idle := s.regs.pc
  let mut F : Abs := {
    a := ⟨s.regs.a, none⟩, x := ⟨s.regs.x, none⟩, y := ⟨s.regs.y, none⟩, sp := s.regs.sp, pc := s.regs.pc,
    ps := s.regs.ps, ram := s.ram, tag := ByteArray.mk (Array.replicate 2048 0), small := Array.replicate 2048 {},
    nmiOn := s.hw.ppu.control.nmiOnVerticalBlank, armed := true, hot := 2, pend := true, polled := true }
  IO.println s!"start: {F.describe}"
  let routines : List UInt16 := [0x8E5C, 0xF2D0]
  let pol : Policy := { Policy.careful with relax := Abs.forget [0x7A7, 0x7A8, 0x7A9, 0x7AA, 0x7AB, 0x7AC, 0x7AD, 0x777] }
  let fuelS := ((← IO.getEnv "SOFT_FUEL").bind String.toNat?).getD 2000000
  let keep : List Nat := [0x75F, 0x75C]
  let mut sums : List Summary := []
  let tStart ← IO.monoMsNow
  let mut totalSteps := 0
  for j in [0:count+1] do
    let mark := F.ram[0x09]!
    let t0 ← IO.monoMsNow
    let mut S : Search := {}
    let mut R : Region := { rom := rom, ok := fun _ => true, stop := fun _ => true, limit := count }
    let mut again := true
    while again do
      R := {
        rom := rom
        ok := fun A => A.nmisMin > count || (A.tag[0x75F]! == 0 && A.ram[0x75F]! == 0 && A.tag[0x75C]! == 0 && A.ram[0x75C]! == 0)
        stop := fun A => A.pc == idle && A.tag[0x09]! == 0 && A.ram[0x09]! != mark
        limit := count
        sums := sums }
      S := match R.next F with
        | some L => R.search pol routines (if j == 1 then 0 else fuelS) { nodes := [F], front := L }
        | none => { stuck := some F }
      if j == 1 then
        let mut go := true
        let mut n := 0
        while go && n < fuelS do
          n := n + 1
          S := R.search pol routines 1 S
          if S.front.isEmpty || S.stuck.isSome || S.need.isSome then go := false
          match S.front.find? (fun (A : Abs) => A.pc == idle && A.tag[9]! == 0 && A.ram[9]! == mark && A.ram[0x6e0]! != F.ram[0x6e0]!) with
          | some A =>
            IO.println s!"ODD after {n}: {A.describe.take 200}"
            IO.println s!"trail {S.trail.map fun (q : UInt16 × UInt8) => hex q.1.toNat}"
            let d := (List.range 2048).filter fun i => !(A.tag[i]! == 0 && F.tag[i]! == 0 && A.ram[i]! == F.ram[i]!) && !(A.tag[i]! == 1 && F.tag[i]! == 1)
            IO.println s!"diff {d.map hex}"
            return 1
          | none => pure ()
      match S.need with
      | some A =>
        let ta ← IO.monoMsNow
        match Abs.summarize rom keep A 2000000 with
        | .ok (U, nodes) =>
          let tb ← IO.monoMsNow
          IO.println s!"summary for {hex A.pc.toNat} (sp {hex A.sp.toNat}): {nodes.length} nodes, {tb - ta} ms"
          IO.println s!"   exit: {U.exit.describe}"
          let touched := (List.range 2048).filter fun i => U.exit.tag[i]! != 2
          IO.println s!"   touched: {touched.map hex}"
          sums := U :: sums
        | .error (why, B) =>
          IO.println s!"run {j}: no summary for {hex A.pc.toNat}: {why} at {B.describe.take 300}"
          return 1
      | none => again := false
    let t1 ← IO.monoMsNow
    totalSteps := totalSteps + S.steps
    if (← IO.getEnv "SOFT_NODES").isSome then
      IO.println s!"nodes: {S.nodes.reverse.map fun (A : Abs) => hex A.pc.toNat}"
      for e in S.exits do
        IO.println s!"   exit: {e.describe}"
        match S.exits with
        | e0 :: _ =>
          let d := (List.range 2048).filter fun i => e.tag[i]! == 0 && e0.tag[i]! == 0 && e.ram[i]! != e0.ram[i]!
          IO.println s!"      differs from the first at {d.map fun i => (hex i, hex e0.ram[i]!.toNat, hex e.ram[i]!.toNat)}"
        | [] => pure ()
    if let some A := S.stuck then
      IO.println s!"run {j}: stuck at {A.describe}"
      return 1
    if !S.front.isEmpty then
      IO.println s!"run {j}: out of fuel; steps {S.steps} nodes {S.nodes.length} front {S.front.length} exits {S.exits.length}"
      IO.println s!"nodes: {S.nodes.reverse.map fun (A : Abs) => hex A.pc.toNat}"
      IO.println s!"front: {S.front.map fun (A : Abs) => (hex A.pc.toNat, hex A.sp.toNat, A.nmisMin)}"
      let cellStr := fun (A : Abs) (i : Nat) => match A.cell i with
        | some st => s!"{st.toList.map fun (v : UInt8) => hex v.toNat}"
        | none => if A.tag[i]! == 2 then "same" else "any"
      let idles := (S.front ++ S.nodes).filter fun (A : Abs) => A.pc == idle
      IO.println s!"mark {hex mark.toNat}"
      for A in idles.take 60 do
        IO.println s!"idle x {hex A.x.v.toNat} y {hex A.y.v.toNat} nmis {A.nmisMin} fc {cellStr A 9} 776 {cellStr A 0x776} 777 {cellStr A 0x777} 6e0 {cellStr A 0x6e0} 773 {cellStr A 0x773} 300 {cellStr A 0x300} 301 {cellStr A 0x301} fa {cellStr A 0xfa} 0 {cellStr A 0} 1 {cellStr A 1} 6fc {cellStr A 0x6fc} 1fb {cellStr A 0x1fb} 4ad {cellStr A 0x4ad}"
      return 1
    match S.exits with
    | [] =>
      let okc := R.check S.nodes [] 2000000
      let t2 ← IO.monoMsNow
      IO.println s!"run {j}: no exits; nodes {S.nodes.length} steps {S.steps} check {okc}; total {t2 - tStart} ms, {totalSteps} steps"
      return 0
    | e :: es =>
      let F' := es.foldl Abs.join e
      let okc := R.check S.nodes [F'] 2000000
      let t2 ← IO.monoMsNow
      if j < 3 || j % 50 == 0 || !okc || (← IO.getEnv "SOFT_ALL").isSome then
        IO.println s!"run {j}: nodes {S.nodes.length} exits {S.exits.length} steps {S.steps} search {t1 - t0} ms check {t2 - t1} ms {okc}"
        IO.println s!"   next: {F'.describe}"
      if !okc then return 1
      F := F'
  return 0

/-- Run `Hunt.check` from frame `start` for `count` handler runs. -/
def huntFrom (cart : Cartridge) (inputs : List Input) (skip start count : Nat) : IO UInt32 := do
  let pw : PowerOn := {}
  let mut s := Console.powerOn cart pw {} (inputs.headD {})
  let mut rest := inputs.drop skip
  for _ in [1:start] do
    let (r, s') := Console.advance cart pw (if rest.isEmpty then [{}] else rest) s
    s := s'
    rest := r
  let s0 : Soft := { regs := s.regs, ram := s.ram, nmiOn := s.hw.ppu.control.nmiOnVerticalBlank, armed := true,
                     hot := 2, pend := true, polled := true }
  let H : Hunt := {
    limit := count, want := [(0x75F, 0), (0x75C, 0)], idle := s.regs.pc, clock := 0x09
    routines := [0x8E5C, 0xF2D0], forget := [0x7A7, 0x7A8, 0x7A9, 0x7AA, 0x7AB, 0x7AC, 0x7AD, 0x777] }
  let t0 ← IO.monoMsNow
  let cands := H.cands cart.prgRom (Abs.ofSoft s0)
  IO.println s!"summaries: {cands.map fun (p : Summary × List Abs) => (hex p.1.entry.pc.toNat, p.2.length)}"
  let ok := H.check cart.prgRom (Abs.ofSoft s0)
  let t1 ← IO.monoMsNow
  IO.println s!"check {ok} in {t1 - t0} ms"
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--hunt", rom, movie, skip, start, count] =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    huntFrom cart inputs skip.toNat! start.toNat! count.toNat!
  | ["--soft", rom, movie, skip, start, count] =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    softFrom cart inputs skip.toNat! start.toNat! count.toNat!
  | "--reads" :: rom :: movie :: skip :: start :: count :: watch =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    readsFrom cart inputs skip.toNat! start.toNat! count.toNat! (watch.map String.toNat!)
  | "--watch" :: rom :: movie :: skip :: start :: count :: watch =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    watchFrom cart inputs skip.toNat! start.toNat! count.toNat! (watch.map fun w => w.toNat!.toUInt16)
  | "--blind" :: rom :: movie :: skip :: start :: count :: ws =>
    let file ← IO.FS.readBinFile rom
    let inputs := (parseFm2 (← IO.FS.readFile movie)).toList
    let some cart := Cartridge.ofINes file {}
      | IO.eprintln "not an iNES image of mapper 0"; return 1
    blindFrom cart inputs skip.toNat! start.toNat! count.toNat! (ws.map parseStretch)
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
      let ram := s.ram
      let mut line := s!"RAM {f} "
      for b in ram.data do
        line := line ++ hex2 b
      out.putStrLn line
    return 0
  | _ =>
    IO.eprintln "usage: nes-replay ROM MOVIE.fm2 [FRAMES [SKIP]]"
    return 2
