import NES.Proof.Abs

/-! # Finding a region

`Region.search` looks for the nodes of a region. Nothing is proved about it: whatever it
returns is checked by `Region.check`. -/

namespace NES

/-- The two have the same stack (above the stack pointer). -/
def Abs.sameStack (A B : Abs) : Bool :=
  allBelow (fun i => i ≤ A.sp.toNat ||
    (A.tag[0x100 + i]! == B.tag[0x100 + i]! && A.ram[0x100 + i]! == B.ram[0x100 + i]!)) 256

/-- The two are at the same place with the same stack. -/
def Abs.alike (A B : Abs) : Bool :=
  A.pc == B.pc && A.sp == B.sp && A.nmiOn == B.nmiOn && A.armed == B.armed && A.hot == B.hot && A.pend == B.pend &&
  A.late == B.late && A.polled == B.polled && A.sameStack B

/-- May two states at the same place be joined? Only if that loses little: the same
flags, index registers and stack, and at most `n` bytes of RAM known in both and
different. -/
def Abs.mergeable (n : Nat) (A B : Abs) : Bool :=
  A.alike B && A.psU == B.psU && (A.ps ^^^ B.ps) &&& ~~~A.psU == 0 && A.a == B.a && A.x == B.x && A.y == B.y &&
  decide (A.conflicts B ≤ n)

/-- How the search joins states: `merge` for two that arrive at a place together, `near`
for one that comes back to a node. -/
structure Policy where
  merge : Abs → Abs → Bool
  near : Abs → Abs → Bool
  /-- forget something about a state before going on from it -/
  relax : Abs → Abs := id

/-- For code that must be followed exactly. -/
def Policy.careful : Policy where
  merge := Abs.mergeable 1
  near := fun A B => A.pend && A.a == B.a && A.mergeable 2 B

/-- Forget the listed bytes wherever an NMI may be taken. -/
def Abs.forget (cells : List Nat) (A : Abs) : Abs :=
  if A.pend then cells.foldl (fun A i => { A with tag := A.tag.set! i 1 }) A else A

/-- Is exactly one of the two accumulators a single known value? -/
def Abs.oneKnownA (A B : Abs) : Bool := A.a.s.isSome != B.a.s.isSome

/-- For a routine's summary: join whatever meets, except a state whose accumulator is
known with one where it is not (a store of a known value to an audio register must stay
a store of a known value). -/
def Policy.loose : Policy where
  merge := fun A B => A.alike B && !A.oneKnownA B
  near := fun A B => A.alike B && !A.oneKnownA B

structure Search where
  nodes : List Abs := []
  front : List Abs := []
  exits : List Abs := []
  steps : Nat := 0
  /-- where the analyser gave up, if it did -/
  stuck : Option Abs := none
  /-- a routine entered with no summary for it -/
  need : Option Abs := none
  /-- where the last steps were taken, latest first (for diagnosis) -/
  trail : List (UInt16 × UInt8) := []

/-- Deeper in the stack first, then the lower address. -/
def Abs.before (A B : Abs) : Bool := A.sp < B.sp || (A.sp == B.sp && A.pc < B.pc)

def pickFirst : Abs → List Abs → Abs
  | best, [] => best
  | best, a :: t => if a.before best then pickFirst a t else pickFirst best t

/-- Join the states that may be joined. The flag says a join happened. -/
def cluster (P : Policy) : List (Abs × Bool) → Abs → List (Abs × Bool)
  | [], a => [(a, false)]
  | (c, j) :: t, a => if P.merge c a then (c.join a, true) :: t else (c, j) :: cluster P t a

/-- Take one state forward. `joined`: it is the join of several, so it must be a node. -/
def Region.advance (R : Region) (P : Policy) (routines : List UInt16) (S : Search) (a : Abs) (joined : Bool) : Search :=
  let a := P.relax a
  if S.stuck.isSome || S.need.isSome then S
  else if a.nmisMin > R.limit then S
  else if R.stop a then { S with exits := a :: S.exits }
  else if S.nodes.any a.sub then S
  else if routines.contains a.pc && !R.sums.any (·.applies a) then { S with need := some a }
  else
    let (a, joined) := match S.nodes.find? (P.near a) with
      | some n => (n.join a, true)
      | none => (a, joined)
    match R.next a with
    | none => { S with stuck := some a }
    | some L =>
      let node := joined || L.length != 1
      { S with
        nodes := if node then a :: S.nodes else S.nodes
        front := L ++ S.front
        steps := S.steps + 1
        trail := ((a.pc, a.sp) :: S.trail).take 40 }

/-- `routines`: entry points that should have summaries. -/
def Region.search (R : Region) (P : Policy) (routines : List UInt16) : Nat → Search → Search
  | 0, S => S
  | f + 1, S =>
    match S.front with
    | [] => S
    | a0 :: t =>
      if S.stuck.isSome || S.need.isSome then S else
      let a := pickFirst a0 t
      let (here, others) := S.front.partition fun b => b.pc == a.pc && b.sp == a.sp
      let S := (here.foldl (cluster P) []).foldl (fun S (c : Abs × Bool) => R.advance P routines S c.1 c.2) { S with front := others }
      R.search P routines f S

/-- The state that knows only what a routine's summary may assume: where it is, the stack
pointer, and the return address on the stack. -/
def Abs.blank (A : Abs) : Abs :=
  let i := 0x100 + A.sp.toNat
  let tag := ByteArray.mk (Array.replicate 2048 2)
  { A with
    a := .any, x := .any, y := .any, ps := A.ps &&& ~~~0xC3, psU := 0xC3
    tag := (tag.set! (i + 1) 0).set! (i + 2) 0, age := none, nmisMin := 0 }

/-- Work out a summary for the routine `A` is entering. `keep`: bytes it must leave alone.
On failure, the state where it went wrong. -/
def Abs.summarize (rom : ByteArray) (keep : List Nat) (A : Abs) (fuel : Nat) :
    Except (String × Abs) (Summary × List Abs) :=
  let i := 0x100 + A.sp.toNat
  if A.tag[i + 1]! != 0 || A.tag[i + 2]! != 0 || i + 2 > 0x1FF then .error ("return address unknown", A) else
  let ret : UInt16 := (A.ram[i + 1]!.toUInt16 ||| (A.ram[i + 2]!.toUInt16 <<< 8)) + 1
  let E := A.blank
  let R := Summary.region rom keep ret (A.sp + 2)
  match R.next E with
  | none => .error ("stuck at entry", E)
  | some L =>
    let S := R.search .loose [] fuel { nodes := [E], front := L }
    match S.stuck, S.front, S.exits with
    | some B, _, _ => .error (s!"stuck after {S.trail.map fun p => (p.1.toNat, p.2.toNat)}", B)
    | none, b :: _, _ => .error ("out of fuel", b)
    | none, [], [] => .error ("never returns", E)
    | none, [], e :: es =>
      let U : Summary := ⟨E, es.foldl Abs.join e, keep⟩
      if U.check rom S.nodes fuel then .ok (U, S.nodes) else .error ("check failed", U.exit)

/-- The nodes and stopping states of the region that starts at `F`, as the search finds
them. On failure, nothing useful. -/
def Region.find (P : Policy) (routines : List UInt16) (fuel : Nat) (R : Region) (F : Abs) : List Abs × List Abs :=
  match R.next F with
  | none => ([], [])
  | some L =>
    let S := R.search P routines fuel { nodes := [F], front := L }
    if S.stuck.isSome || S.need.isSome || !S.front.isEmpty then ([], []) else (S.nodes, S.exits)

/-- Summaries for the routines the search runs into from `F`, each with the nodes that
witness it. -/
def Region.findSums (P : Policy) (routines : List UInt16) (keep : List Nat) (fuel : Nat) (R : Region) (F : Abs) :
    Nat → List (Summary × List Abs) → List (Summary × List Abs)
  | 0, acc => acc
  | n + 1, acc =>
    let R' : Region := { R with sums := acc.map fun (p : Summary × List Abs) => p.1 }
    match R'.next F with
    | none => acc
    | some L =>
      match (R'.search P routines fuel { nodes := [F], front := L }).need with
      | none => acc
      | some A =>
        match A.summarize R.rom keep fuel with
        | .ok p => Region.findSums P routines keep fuel R F n (p :: acc)
        | .error _ => acc

end NES
