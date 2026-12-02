import NES.Proof.Soft
import NES.Proof.Dep

/-! # An analyser for the machine without hardware

An `Abs` stands for a set of `Soft` states: for each register a set of bytes it may hold,
for each status flag whether it is known, and for each byte of RAM either its value, a
small set of values, or nothing at all. `Abs.step` runs one instruction on all of them at
once and returns a few `Abs` that between them cover every state the instruction can
lead to.

It does so by running the CPU model's own instruction on every combination of the
unknown registers the instruction looks at and the unknown bytes it reads. Which
registers an instruction looks at and which it changes is the one thing taken from a
table (`depOf`); everything else is the model's code. -/

namespace NES

/-! ## Sets of bytes -/

/-- A set of bytes, as 256 bits. -/
structure BSet where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  deriving DecidableEq, Inhabited

namespace BSet

def full : BSet := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

@[inline] def bit (v : UInt8) : UInt64 := 1 <<< (v &&& 63).toUInt64

def single (v : UInt8) : BSet :=
  ⟨if v < 64 then bit v else 0, if 64 ≤ v ∧ v < 128 then bit v else 0,
   if 128 ≤ v ∧ v < 192 then bit v else 0, if 192 ≤ v then bit v else 0⟩

def mem (s : BSet) (v : UInt8) : Bool :=
  (if v < 64 then s.w0 else if v < 128 then s.w1 else if v < 192 then s.w2 else s.w3) &&& bit v != 0

def union (a b : BSet) : BSet := ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

def subset (a b : BSet) : Bool :=
  a.w0 &&& ~~~b.w0 == 0 && a.w1 &&& ~~~b.w1 == 0 && a.w2 &&& ~~~b.w2 == 0 && a.w3 &&& ~~~b.w3 == 0

def insert (s : BSet) (v : UInt8) : BSet := s.union (single v)

/-- Every byte. -/
def bytes : List UInt8 := (List.range 256).map Nat.toUInt8

def toList (s : BSet) : List UInt8 := bytes.filter s.mem

def ofList (l : List UInt8) : BSet := l.foldl insert {}

end BSet

/-- What is known of one register: it holds one of `vals`. `v` is one of them. -/
structure AV where
  v : UInt8 := 0
  s : Option BSet := none
  deriving DecidableEq, Inhabited

namespace AV

def vals (a : AV) : List UInt8 := match a.s with | none => [a.v] | some s => s.toList
def has (a : AV) (x : UInt8) : Bool := match a.s with | none => x == a.v | some s => s.mem x
def set (a : AV) : BSet := match a.s with | none => .single a.v | some s => s
def ofSet (v : UInt8) (s : BSet) : AV := if s == .single v then ⟨v, none⟩ else ⟨v, some s⟩
def join (a b : AV) : AV :=
  match a.s, b.s with
  | none, none => if a.v == b.v then a else ⟨a.v, some ((BSet.single a.v).insert b.v)⟩
  | _, _ => ⟨a.v, some (a.set.union b.set)⟩
def sub (a b : AV) : Bool :=
  match b.s with
  | none => a.s.isNone && a.v == b.v
  | some s => match a.s with | none => s.mem a.v | some t => t.subset s
def any : AV := ⟨0, some .full⟩

end AV

/-! ## Abstract states -/

/-- A set of `Soft` states. A byte of RAM is tagged 0 (it holds `ram[i]`), 1 (anything),
2 (unknown, but what it held when the analysis began), or 3 (one of `small[i]`). -/
structure Abs where
  a : AV := {}
  x : AV := {}
  y : AV := {}
  sp : UInt8 := 0
  pc : UInt16 := 0
  /-- the status byte; the bits in `psU` are unknown -/
  ps : UInt8 := 0
  psU : UInt8 := 0
  ram : ByteArray
  tag : ByteArray
  small : Array BSet
  nmiOn : Bool := false
  armed : Bool := false
  hot : Nat := 0
  /-- instructions since the last NMI, if fewer than `Soft.gap` -/
  age : Option Nat := none
  /-- at least this many NMIs have been taken -/
  nmisMin : Nat := 0
  /-- an NMI may be taken right now -/
  pend : Bool := false
  /-- during an instruction: a write had turned NMIs on before its last bus access -/
  late : Bool := false
  /-- the PPU's status register has certainly been read since the last NMI, before any
  write turned NMIs on -/
  polled : Bool := false
  deriving Inhabited

/-! ## Running an instruction on every case -/

/-- The writes of one run, latest first. -/
abbrev Log := List (UInt16 × UInt8)

def Log.find : Log → Nat → Option UInt8
  | [], _ => none
  | (a, v) :: t, i => if a < 0x2000 && (a &&& 0x07FF).toNat == i then some v else Log.find t i

/-- The bytes of RAM written. -/
def Log.cells : Log → List Nat
  | [] => []
  | (a, _) :: t => if a < 0x2000 then (a &&& 0x07FF).toNat :: Log.cells t else Log.cells t

/-- The values written to the PPU's control register, latest first. -/
def Log.ctl : Log → List UInt8
  | [] => []
  | (a, v) :: t =>
    if a < 0x2000 then Log.ctl t else if a < 0x4000 && a &&& 7 == 0 then v :: Log.ctl t else Log.ctl t

/-- How a read is entered in the log: as a write to ROM, which changes nothing. The log
then lists every bus access, so it tells which one was the last. -/
def Log.readMark : UInt16 × UInt8 := (0xFFFF, 0)

/-- Did a write switch the sample channel on? -/
def Log.dmc : Log → Bool
  | [] => false
  | (a, v) :: t => (a == 0x4015 && v &&& 0x10 != 0) || Log.dmc t

/-- Had a write turned NMIs on before the latest bus access in the log? `armed` and `late`
are what held before the first. -/
def Log.late (armed late : Bool) : Log → Bool
  | [] => late
  | _ :: t => armed || (Log.ctl t).any (· &&& 0x80 != 0)

/-- One run of an instruction: the registers after it, its writes, and the values it
assumed for bytes of RAM known to hold one of a few. -/
structure Out where
  regs : Regs
  log : Log
  picks : List (Nat × UInt8)
  /-- the run read the PPU's status register before any write had turned NMIs on -/
  polled : Bool := false
  deriving Inhabited

/-- What a read can return: one value; any of a list; or any of a list, each of which is
a case of its own for RAM byte `i`. -/
inductive Vals where
  | one (v : UInt8)
  | many (vs : List UInt8)
  /-- any byte, and RAM byte `i` reads the same for the rest of the instruction -/
  | same (i : Nat)
  | pick (i : Nat) (vs : List UInt8)

/-- `seen`: bytes of RAM the instruction has already read without knowing them. -/
def Abs.readVals (rom : ByteArray) (A : Abs) (addr : UInt16) (l : Log) (picks seen : List (Nat × UInt8)) : Vals :=
  if addr < 0x2000 then
    let i := (addr &&& 0x07FF).toNat
    match l.find i with
    | some v => .one v
    | none =>
      let t := A.tag[i]!
      if t == 0 then .one A.ram[i]!
      else if t < 3 then
        match seen.find? (·.1 == i) with
        | some (_, v) => .one v
        | none => .same i
      else match picks.find? (·.1 == i) with
        | some (_, v) => .one v
        | none => .pick i (A.small[i]!).toList
  else if addr ≥ 0x8000 then .one rom[(addr.toNat - 0x8000) % rom.size]!
  else .many BSet.bytes

/-- After a read of `addr`: has the run read the PPU's status register before any write
turned NMIs on? `l` is the log before the read. -/
def Abs.poll (A : Abs) (addr : UInt16) (l : Log) (q : Bool) : Bool :=
  q || (Soft.isStatus addr && !(A.armed || l.ctl.any (· &&& 0x80 != 0)))

/-- No more runs of one instruction than this. -/
def Abs.budget : Nat := 70000
/-- For an instruction that only loads or compares, give up on exactness sooner. -/
def Abs.pureBudget : Nat := 600

/-- Every run of `p` from registers `r`, added to `acc`. `none`: too many, or the program
asks something the analyser does not answer. -/
def Abs.walk {α} (rom : ByteArray) (A : Abs) (nmi : Option Bool) (budget : Nat) :
    Prog α → Regs → Log → Bool → List (Nat × UInt8) → List (Nat × UInt8) → List Out × Nat → Option (List Out × Nat)
  | .done _, r, l, q, p, _, (acc, n) => if n ≥ budget then none else some (⟨r, l, p, q⟩ :: acc, n + 1)
  | .getRegs f, r, l, q, p, sn, st => walk rom A nmi budget (f r) r l q p sn st
  | .setRegs r' f, _, l, q, p, sn, st => walk rom A nmi budget (f ()) r' l q p sn st
  | .read addr f, r, l, q, p, sn, st =>
    let q := A.poll addr l q
    match A.readVals rom addr l p sn with
    | .one v => walk rom A nmi budget (f v) r (Log.readMark :: l) q p sn st
    | .many vs => vs.foldlM (fun st v => walk rom A nmi budget (f v) r (Log.readMark :: l) q p sn st) st
    | .same i => BSet.bytes.foldlM (fun st v => walk rom A nmi budget (f v) r (Log.readMark :: l) q p ((i, v) :: sn) st) st
    | .pick i vs => vs.foldlM (fun st v => walk rom A nmi budget (f v) r (Log.readMark :: l) q ((i, v) :: p) sn st) st
  | .write addr v f, r, l, q, p, sn, st => walk rom A nmi budget (f ()) r ((addr, v) :: l) q p sn st
  | .cycle _, _, _, _, _, _, _ => none
  | .takeNmi f, r, l, q, p, sn, st =>
    match nmi with
    | some b => walk rom A nmi budget (f b) r l q p sn st
    | none => none
  | .quirk _ f, r, l, q, p, sn, st => walk rom A nmi budget (f ()) r l q p sn st

/-- The registers to start from: every value of the unknown ones the instruction looks at. -/
def Abs.variants (A : Abs) (d : Dep) (pc : UInt16) : List Regs :=
  let as := if d.ra then A.a.vals else [A.a.v]
  let xs := if d.rx then A.x.vals else [A.x.v]
  let ys := if d.ry then A.y.vals else [A.y.v]
  let m := A.psU &&& d.rps
  let pss := if m == 0 then [A.ps] else BSet.bytes.filter fun p => (p ^^^ A.ps) &&& ~~~m == 0
  as.flatMap fun a => xs.flatMap fun x => ys.flatMap fun y => pss.map fun ps =>
    { a, x, y, sp := A.sp, pc, ps }

def Abs.setKnown (A : Abs) (i : Nat) (v : UInt8) : Abs :=
  { A with ram := A.ram.set! i v, tag := A.tag.set! i 0 }

/-- Byte `i` holds one of `s`; `v` is one of them. -/
def Abs.setCell (A : Abs) (i : Nat) (v : UInt8) (s : BSet) : Abs :=
  if s == .single v then A.setKnown i v
  else if s.toList.length > 4 then { A with tag := A.tag.set! i 1 }
  else { A with tag := A.tag.set! i 3, small := A.small.set! i s }

/-- The set a byte of RAM may hold, if it is known to hold one of a few. -/
def Abs.cell (A : Abs) (i : Nat) : Option BSet :=
  let t := A.tag[i]!
  if t == 0 then some (.single A.ram[i]!) else if t < 3 then none else some A.small[i]!

/-- The clock after an instruction that began in `A0` and ended in `A`. -/
def Abs.tick (A0 A : Abs) : Abs :=
  { A with
    age := match A.age with | some n => if n + 1 < Soft.gap then some (n + 1) else none | none => none
    hot := if A.nmiOn then 2 else A.hot - 1
    pend := A.late || (decide (0 < A0.hot) && A0.age.isNone)
    late := false }

/-- The registers after a group of runs; `o` is the first of them. -/
def Abs.afterRegs (A : Abs) (d : Dep) (o : Out) (G : List Out) : Abs :=
  let m := d.rps ||| d.wps
  { A with
    a := if d.ra || d.wa then AV.ofSet o.regs.a (BSet.ofList (G.map (·.regs.a))) else A.a
    x := if d.rx || d.wx then AV.ofSet o.regs.x (BSet.ofList (G.map (·.regs.x))) else A.x
    y := if d.ry || d.wy then AV.ofSet o.regs.y (BSet.ofList (G.map (·.regs.y))) else A.y
    sp := o.regs.sp
    pc := o.regs.pc
    ps := (A.ps &&& ~~~m) ||| (o.regs.ps &&& m)
    psU := (A.psU &&& ~~~m) ||| G.foldl (fun acc g => acc ||| ((g.regs.ps ^^^ o.regs.ps) &&& m)) 0
    nmiOn := match o.log.ctl with | [] => A.nmiOn | v :: _ => v &&& 0x80 != 0
    armed := A.armed || o.log.ctl.any (· &&& 0x80 != 0)
    late := G.any fun g => g.log.late A.armed (A.armed || A.late)
    polled := A.polled || G.all (·.polled) }

/-- The state after a group of runs that end at the same place: the first stands for the
group, and each register and each byte written holds what one of them left there. -/
def Abs.after (A : Abs) (d : Dep) (G : List Out) : Option Abs :=
  match G with
  | [] => none
  | o :: _ =>
    if G.all (fun g => g.regs.sp == o.regs.sp && g.regs.pc == o.regs.pc && g.log.cells == o.log.cells &&
        g.log.ctl == o.log.ctl && !g.log.dmc) then
      some (o.log.cells.foldl (fun A i =>
          A.setCell i ((o.log.find i).getD 0) (BSet.ofList (G.map fun g => (g.log.find i).getD 0)))
        (o.picks.foldl (fun A p => A.setKnown p.1 p.2) (A.afterRegs d o G)))
    else none

/-- What decides which group a run is in: where it ends, the flags it wrote, and the
bytes it assumed. -/
def Out.key (d : Dep) (o : Out) : UInt16 × UInt8 × List (Nat × UInt8) :=
  (o.regs.pc, o.regs.ps &&& d.wps, o.picks)

/-- Sort runs into groups. -/
def groupOuts (d : Dep) (outs : List Out) : List (List Out) :=
  ((outs.map (Out.key d)).eraseDups).map fun k => outs.filter fun o => Out.key d o == k

/-- All runs of `p` from this state. -/
def Abs.runs {α} (rom : ByteArray) (A : Abs) (d : Dep) (nmi : Option Bool) (p : Prog α) (pc : UInt16) : Option (List Out) :=
  ((A.variants d pc).foldlM (fun st r => A.walk rom nmi (if d.pure then Abs.pureBudget else Abs.budget) p r [] false [] [] st)
    ([], 0)).map (·.1)

/-- Is the I flag known to be set? -/
def Abs.iSet (A : Abs) : Bool := A.psU &&& 0x04 == 0 && A.ps &&& 0x04 != 0

/-- The states a list of runs leads to, group by group. -/
def Abs.grouped (A : Abs) (d : Dep) (outs : List Out) : Option (List Abs) :=
  (groupOuts d outs).mapM fun G => A.after d G

/-- For an instruction that only loads or compares and has too many runs to follow: what
it may write is unknown afterwards. -/
def Abs.coarse (A : Abs) (d : Dep) : Abs :=
  { A with
    a := if d.wa then AV.any else A.a
    x := if d.wx then AV.any else A.x
    y := if d.wy then AV.any else A.y
    pc := A.pc + d.len
    psU := A.psU ||| d.wps
    late := A.armed || A.late }

/-- The states after the instruction with opcode `op`, the clock aside. -/
def Abs.instrSuccs (rom : ByteArray) (A : Abs) (op : UInt8) : Option (List Abs) :=
  match depOf op with
  | none => none
  | some d =>
    match A.runs rom d none (Cpu.body op) (A.pc + 1) with
    | some outs => A.grouped d outs
    | none => if d.pure then some [A.coarse d] else none

/-- An NMI has been taken. -/
def Abs.taken (C : Abs) : Abs :=
  { C with armed := false, age := some 0, nmisMin := C.nmisMin + (if C.polled then 1 else 0), pend := false,
           late := false, polled := false }

/-- The states after the interrupt sequence. -/
def Abs.nmi (rom : ByteArray) (B : Abs) : Option (List Abs) :=
  match B.runs rom Dep.irq (some true) Cpu.irq B.pc with
  | none => none
  | some outs => (B.grouped Dep.irq outs).map (·.map Abs.taken)

/-- One step: states that cover everything it can lead to. `none`: the analyser cannot
tell. -/
def Abs.step (rom : ByteArray) (A : Abs) : Option (List Abs) :=
  if A.pc ≥ 0x8000 && A.iSet then
    match A.instrSuccs rom rom[(A.pc.toNat - 0x8000) % rom.size]! with
    | none => none
    | some succs =>
      if (succs.map (Abs.tick A)).all Abs.iSet then
        if A.pend then (A.nmi rom).map (succs.map (Abs.tick A) ++ ·) else some (succs.map (Abs.tick A))
      else none
  else none

/-! ## Comparing and joining -/

/-- `f` holds for every `i < n`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

def Abs.cellSub (A B : Abs) (i : Nat) : Bool :=
  let tb := B.tag[i]!
  if tb == 1 then true
  else
    let ta := A.tag[i]!
    if tb == 2 then ta == 2
    else if tb == 0 then ta == 0 && A.ram[i]! == B.ram[i]!
    else if ta == 0 then B.small[i]!.mem A.ram[i]!
    else if ta < 3 then false
    else A.small[i]!.subset B.small[i]!

/-- Every state of `A` is a state of `B`. -/
def Abs.sub (A B : Abs) : Bool :=
  A.pc == B.pc && A.sp == B.sp && A.nmiOn == B.nmiOn && A.armed == B.armed && A.hot == B.hot && A.pend == B.pend &&
  B.ram.size == 2048 && B.tag.size == 2048 && B.small.size == 2048 &&
  (B.age.isNone || A.age == B.age) && decide (B.nmisMin ≤ A.nmisMin) &&
  A.a.sub B.a && A.x.sub B.x && A.y.sub B.y &&
  A.psU &&& ~~~B.psU == 0 && (A.ps ^^^ B.ps) &&& ~~~B.psU == 0 &&
  allBelow (A.cellSub B) 2048 && (!A.late || B.late) && (!B.polled || A.polled)

/-- One byte of the join. -/
def Abs.joinCell (A B : Abs) (C : Abs) (i : Nat) : Abs :=
  let ta := A.tag[i]!
  let tb := B.tag[i]!
  if ta == 0 && tb == 0 && A.ram[i]! == B.ram[i]! then C
  else if ta == 2 && tb == 2 then C
  else match A.cell i, B.cell i with
    | some s, some t => C.setCell i A.ram[i]! (s.union t)
    | _, _ => { C with tag := C.tag.set! i 1 }

def foldBelow {β} (f : β → Nat → β) : Nat → β → β
  | 0, b => b
  | n + 1, b => foldBelow f n (f b n)

/-- A state that covers both. They must be at the same place. -/
def Abs.join (A B : Abs) : Abs :=
  let C : Abs := { A with
    a := A.a.join B.a, x := A.x.join B.x, y := A.y.join B.y
    psU := A.psU ||| B.psU ||| (A.ps ^^^ B.ps)
    age := if A.age == B.age then A.age else none
    nmisMin := min A.nmisMin B.nmisMin
    late := A.late || B.late
    polled := A.polled && B.polled }
  foldBelow (A.joinCell B) 2048 C

/-- How many bytes of RAM are known in both and differ. -/
def Abs.conflicts (A B : Abs) : Nat :=
  foldBelow (fun n i =>
    match A.cell i, B.cell i with
    | some s, some t => if s.subset t || t.subset s then n else n + 1
    | _, _ => n) 2048 0

/-! ## Summaries of routines

A summary says what a routine does from any state that enters it with a given stack
pointer and return address: `exit` covers every state it can return in, with the bytes it
never touched still tagged 2 ("as it was"). -/

structure Summary where
  entry : Abs
  exit : Abs
  /-- bytes the routine leaves alone -/
  keep : List Nat := []

/-- Does the state enter the routine the way the summary assumes? -/
def Summary.applies (U : Summary) (A : Abs) : Bool :=
  let E := U.entry
  A.pc == E.pc && A.sp == E.sp && A.nmiOn == E.nmiOn && A.armed == E.armed && A.hot == E.hot &&
  A.pend == E.pend && E.age.isNone &&
  A.a.sub E.a && A.x.sub E.x && A.y.sub E.y &&
  A.psU &&& ~~~E.psU == 0 && (A.ps ^^^ E.ps) &&& ~~~E.psU == 0 &&
  allBelow (fun i =>
    let t := E.tag[i]!
    if t == 2 then true else if t == 0 then A.tag[i]! == 0 && A.ram[i]! == E.ram[i]! else false) 2048 &&
  (!A.late || E.late) && A.polled == E.polled

/-- One byte of the state after the routine. -/
def Summary.applyCell (X B : Abs) (i : Nat) : Abs :=
  if X.tag[i]! == 2 then B
  else if X.tag[i]! == 0 then B.setKnown i X.ram[i]!
  else if X.tag[i]! == 1 then { B with tag := B.tag.set! i 1 }
  else { B with tag := B.tag.set! i 3, small := B.small.set! i X.small[i]! }

/-- The state after the routine: what the summary's exit says, and the caller's own bytes
where the routine touched nothing. -/
def Summary.apply (U : Summary) (A : Abs) : Abs :=
  foldBelow (Summary.applyCell U.exit) 2048 { A with
    a := U.exit.a, x := U.exit.x, y := U.exit.y, sp := U.exit.sp, pc := U.exit.pc, ps := U.exit.ps,
    psU := U.exit.psU, nmiOn := U.exit.nmiOn, armed := U.exit.armed, hot := U.exit.hot, age := none,
    pend := U.exit.pend, late := U.exit.late, polled := U.exit.polled }

/-! ## Regions

A region is a list of states (`nodes`) such that following the analyser from any of them
leads, on every branch, back under one of them or to an exit. -/

structure Region where
  rom : ByteArray
  /-- holds of every state visited -/
  ok : Abs → Bool
  /-- where the region ends -/
  stop : Abs → Bool
  /-- states with more NMIs behind them than this need no cover -/
  limit : Nat
  sums : List Summary := []

/-- One step of the analyser: a routine's summary where one applies, else one instruction. -/
def Region.next (R : Region) (A : Abs) : Option (List Abs) :=
  match R.sums.find? (·.applies A) with
  | some U => some [U.apply A]
  | none => A.step R.rom

/-- Follow the analyser from `A` until every branch is under a node, at an exit, or past
the limit. -/
def Region.chase (R : Region) (nodes exits : List Abs) : Nat → Abs → Bool
  | 0, _ => false
  | f + 1, A =>
    R.ok A && (
      if A.nmisMin > R.limit then true
      else if R.stop A then exits.any A.sub
      else if nodes.any A.sub then true
      else match R.next A with
        | none => false
        | some L => L.all (R.chase nodes exits f))

/-- The region is closed. -/
def Region.check (R : Region) (nodes exits : List Abs) (fuel : Nat) : Bool :=
  nodes.all fun N =>
    R.ok N && !R.stop N && decide (N.nmisMin ≤ R.limit) &&
    match R.next N with
    | none => false
    | some L => L.all (R.chase nodes exits fuel)

/-- The region a routine's summary is checked on: from the entry until it returns to
`pc` with stack pointer `sp`, with no NMI possible and the bytes of `keep` untouched. -/
def Summary.region (rom : ByteArray) (keep : List Nat) (pc : UInt16) (sp : UInt8) : Region where
  rom := rom
  ok := fun B => !B.pend && B.nmisMin == 0 && keep.all fun c => B.tag[c]! == 2
  stop := fun B => B.pc == pc && B.sp == sp
  limit := 0

/-- The summary is right, as witnessed by `nodes`. -/
def Summary.check (rom : ByteArray) (U : Summary) (nodes : List Abs) (fuel : Nat) : Bool :=
  U.entry.sub U.entry && U.entry.nmisMin == 0 && nodes.any U.entry.sub &&
  (Summary.region rom U.keep U.exit.pc U.exit.sp).check nodes [U.exit] fuel

/-- One link of a chain: `S` is what the search proposed for the region from `F`, and
`k` checks the rest of the chain from where this region stops. -/
def Region.link (R : Region) (fuel : Nat) (F : Abs) (S : List Abs × List Abs) (k : Abs → Bool) : Bool :=
  S.1.any F.sub &&
  match S.2 with
  | [] => R.check S.1 [] fuel
  | e :: es => R.check S.1 [es.foldl Abs.join e] fuel && k (es.foldl Abs.join e)

/-- A chain of regions, each starting where the one before stopped. `search` proposes
the nodes and the stopping states of a region; nothing is assumed of it. -/
def Region.chain (rom : ByteArray) (ok : Abs → Bool) (limit : Nat) (sums : List Summary)
    (stopOf : Abs → Abs → Bool) (search : Region → Abs → List Abs × List Abs) (fuel : Nat) : Nat → Abs → Bool
  | 0, _ => false
  | n + 1, F =>
    Region.link { rom, ok, stop := stopOf F, limit, sums } fuel F
      (search { rom, ok, stop := stopOf F, limit, sums } F)
      (Region.chain rom ok limit sums stopOf search fuel n)

end NES
