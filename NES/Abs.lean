import NES.Soft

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
  if v < 64 then ⟨bit v, 0, 0, 0⟩ else if v < 128 then ⟨0, bit v, 0, 0⟩
  else if v < 192 then ⟨0, 0, bit v, 0⟩ else ⟨0, 0, 0, bit v⟩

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
2 (unknown, but what it held when the analysis began), or `3 + n` (one of `sets[n]`). -/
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
  sets : Array BSet := #[]
  nmiOn : Bool := false
  armed : Bool := false
  hot : Nat := 0
  /-- instructions since the last NMI, if fewer than 16 -/
  age : Option Nat := none
  /-- at least this many NMIs have been taken -/
  nmisMin : Nat := 0
  /-- an NMI may be taken right now -/
  pend : Bool := false
  deriving Inhabited

/-- Which registers an instruction looks at (`r…`) and which it may change (`w…`); for the
status byte, which bits. The program counter and the stack pointer are always known.
`pure`: the instruction writes nothing and falls through to `pc + len`. -/
structure Dep where
  ra : Bool := false
  rx : Bool := false
  ry : Bool := false
  rps : UInt8 := 0
  wa : Bool := false
  wx : Bool := false
  wy : Bool := false
  wps : UInt8 := 0
  pure : Bool := false
  len : UInt16 := 1
  deriving Inhabited, DecidableEq

def Dep.forOp : Op → Option Dep
  | .adc | .sbc => some { ra := true, rps := 0x01, wa := true, wps := 0xC3, pure := true }
  | .and | .eor | .ora => some { ra := true, wa := true, wps := 0x82, pure := true }
  | .aslAcc | .lsrAcc => some { ra := true, wa := true, wps := 0x83 }
  | .rolAcc | .rorAcc => some { ra := true, rps := 0x01, wa := true, wps := 0x83 }
  | .aslMemory | .lsrMemory => some { wps := 0x83 }
  | .rolMemory | .rorMemory => some { rps := 0x01, wps := 0x83 }
  | .bcc | .bcs => some { rps := 0x01 }
  | .beq | .bne => some { rps := 0x02 }
  | .bmi | .bpl => some { rps := 0x80 }
  | .bvc | .bvs => some { rps := 0x40 }
  | .bit => some { ra := true, wps := 0xC2, pure := true }
  | .clc | .sec => some { wps := 0x01 }
  | .cld | .sed => some { wps := 0x08 }
  | .cli | .sei => some { wps := 0x04 }
  | .clv => some { wps := 0x40 }
  | .cpa => some { ra := true, wps := 0x83, pure := true }
  | .cpx => some { rx := true, wps := 0x83, pure := true }
  | .cpy => some { ry := true, wps := 0x83, pure := true }
  | .dec | .inc => some { wps := 0x82 }
  | .dex | .inx => some { rx := true, wx := true, wps := 0x82 }
  | .dey | .iny => some { ry := true, wy := true, wps := 0x82 }
  | .jmpAbs | .jmpInd | .jsr | .rts | .nop => some {}
  | .rti | .plp => some { wps := 0xFF }
  | .lda => some { wa := true, wps := 0x82, pure := true }
  | .ldx => some { wx := true, wps := 0x82, pure := true }
  | .ldy => some { wy := true, wps := 0x82, pure := true }
  | .pha | .sta => some { ra := true }
  | .php => some { rps := 0xFF }
  | .pla => some { wa := true, wps := 0x82 }
  | .stx | .txs => some { rx := true }
  | .sty => some { ry := true }
  | .tax => some { ra := true, wx := true, wps := 0x82 }
  | .tay => some { ra := true, wy := true, wps := 0x82 }
  | .tsx => some { wx := true, wps := 0x82 }
  | .txa => some { rx := true, wa := true, wps := 0x82 }
  | .tya => some { ry := true, wa := true, wps := 0x82 }
  | _ => none

/-- The table for an operation in an addressing mode: the operation's entry, plus the
index register the mode adds. -/
def Dep.forMode (o : Op) (mode : AddrMode) : Option Dep :=
  match Dep.forOp o with
  | none => none
  | some d =>
    let d := match mode with
      | .zeroX | .absX | .absXW | .indX => { d with rx := true }
      | .zeroY | .absY | .absYW | .indY | .indYW => { d with ry := true }
      | _ => d
    let len : UInt16 := match mode with
      | .none | .acc | .imp => 1
      | .imm | .rel | .zero | .zeroX | .zeroY | .indX | .indY | .indYW => 2
      | _ => 3
    some { d with len := len }

/-- The table for an opcode. -/
def depOf (op : UInt8) : Option Dep := Dep.forMode opTable[op.toNat]! addrModeTable[op.toNat]!

/-- The interrupt sequence pushes the whole status byte and sets I. -/
def Dep.irq : Dep := { rps := 0xFF, wps := 0x04 }

/-- An operation in an addressing mode, after its opcode byte. -/
def Cpu.bodyOf (o : Op) (mode : AddrMode) : Prog Unit := do
  let operand ← Cpu.fetchOperand mode
  Cpu.execOp o mode operand

/-- The instruction after its opcode byte. -/
def Cpu.body (op : UInt8) : Prog Unit := Cpu.bodyOf opTable[op.toNat]! addrModeTable[op.toNat]!

/-! ## Running an instruction on every case -/

/-- The writes of one run, latest first. -/
abbrev Log := List (UInt16 × UInt8)

def Log.find : Log → Nat → Option UInt8
  | [], _ => none
  | (a, v) :: t, i => if a < 0x2000 && (a &&& 0x07FF).toNat == i then some v else Log.find t i

/-- One run of an instruction: the registers after it, its writes, and the values it
assumed for bytes of RAM known to hold one of a few. -/
structure Out where
  regs : Regs
  log : Log
  picks : List (Nat × UInt8)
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
        | none => .pick i (A.sets[t.toNat - 3]!).toList
  else if addr ≥ 0x8000 then .one rom[(addr.toNat - 0x8000) % rom.size]!
  else .many BSet.bytes

/-- No more runs of one instruction than this. -/
def Abs.budget : Nat := 70000
/-- For an instruction that only loads or compares, give up on exactness sooner. -/
def Abs.pureBudget : Nat := 600

/-- Every run of `p` from registers `r`, added to `acc`. `none`: too many, or the program
asks something the analyser does not answer. -/
def Abs.walk {α} (rom : ByteArray) (A : Abs) (nmi : Option Bool) (budget : Nat) :
    Prog α → Regs → Log → List (Nat × UInt8) → List (Nat × UInt8) → List Out × Nat → Option (List Out × Nat)
  | .done _, r, l, p, _, (acc, n) => if n ≥ budget then none else some (⟨r, l, p⟩ :: acc, n + 1)
  | .getRegs f, r, l, p, sn, st => walk rom A nmi budget (f r) r l p sn st
  | .setRegs r' f, _, l, p, sn, st => walk rom A nmi budget (f ()) r' l p sn st
  | .read addr f, r, l, p, sn, st =>
    match A.readVals rom addr l p sn with
    | .one v => walk rom A nmi budget (f v) r l p sn st
    | .many vs => vs.foldlM (fun st v => walk rom A nmi budget (f v) r l p sn st) st
    | .same i => BSet.bytes.foldlM (fun st v => walk rom A nmi budget (f v) r l p ((i, v) :: sn) st) st
    | .pick i vs => vs.foldlM (fun st v => walk rom A nmi budget (f v) r l ((i, v) :: p) sn st) st
  | .write addr v f, r, l, p, sn, st => walk rom A nmi budget (f ()) r ((addr, v) :: l) p sn st
  | .cycle _, _, _, _, _, _ => none
  | .takeNmi f, r, l, p, sn, st =>
    match nmi with
    | some b => walk rom A nmi budget (f b) r l p sn st
    | none => none
  | .quirk _ f, r, l, p, sn, st => walk rom A nmi budget (f ()) r l p sn st

/-- `base` with every choice of the bits of `m`. -/
def bitChoices (m base : UInt8) : List UInt8 :=
  (List.range 8).foldl (fun acc i =>
    let b : UInt8 := (1 : UInt8) <<< (Nat.toUInt8 i)
    if m &&& b != 0 then acc ++ acc.map (· ||| b) else acc) [base &&& ~~~m]

/-- The registers to start from: every value of the unknown ones the instruction looks at. -/
def Abs.variants (A : Abs) (d : Dep) (pc : UInt16) : List Regs :=
  let as := if d.ra then A.a.vals else [A.a.v]
  let xs := if d.rx then A.x.vals else [A.x.v]
  let ys := if d.ry then A.y.vals else [A.y.v]
  let pss := bitChoices (A.psU &&& d.rps) A.ps
  as.flatMap fun a => xs.flatMap fun x => ys.flatMap fun y => pss.map fun ps =>
    { a, x, y, sp := A.sp, pc, ps }

/-- Writes that matter: RAM, by index, and the PPU's registers, by number. -/
def Log.norm (l : Log) : List (UInt16 × UInt8) :=
  (l.filter fun e => e.1 < 0x4000).reverse.map fun e =>
    if e.1 < 0x2000 then (e.1 &&& 0x07FF, e.2) else (0x2000 ||| (e.1 &&& 7), e.2)

def Abs.setKnown (A : Abs) (i : Nat) (v : UInt8) : Abs :=
  { A with ram := A.ram.set! i v, tag := A.tag.set! i 0 }

/-- Byte `i` holds one of `s`. -/
def Abs.setCell (A : Abs) (i : Nat) (v : UInt8) (s : BSet) : Abs :=
  if s == .single v then A.setKnown i v
  else if s.toList.length > 4 then { A with tag := A.tag.set! i 1 }
  else match A.sets.findIdx? (· == s) with
    | some n => { A with ram := A.ram.set! i v, tag := A.tag.set! i (n + 3).toUInt8 }
    | none =>
      if A.sets.size ≥ 250 then { A with tag := A.tag.set! i 1 }
      else { A with ram := A.ram.set! i v, tag := A.tag.set! i (A.sets.size + 3).toUInt8, sets := A.sets.push s }

/-- The set a byte of RAM may hold, if it is known to hold one of a few. -/
def Abs.cell (A : Abs) (i : Nat) : Option BSet :=
  let t := A.tag[i]!
  if t == 0 then some (.single A.ram[i]!) else if t < 3 then none else some A.sets[t.toNat - 3]!

/-- Apply the writes of a group of runs that wrote to the same places. `ws` is the first
run's writes, `rest` the others' values, position by position. -/
def Abs.applyWrites (A : Abs) : List (UInt16 × UInt8) → List (List UInt8) → Option Abs
  | [], _ => some A
  | (a, v) :: ws, rest =>
    let others := rest.map List.headD |>.map (· v)
    let rest' := rest.map List.tail
    if a < 0x2000 then
      (A.setCell a.toNat v (others.foldl BSet.insert (.single v))).applyWrites ws rest'
    else if a == 0x2000 then
      if others.all (· == v) then
        ({ A with nmiOn := v &&& 0x80 != 0, armed := A.armed || v &&& 0x80 != 0 }).applyWrites ws rest'
      else none
    else A.applyWrites ws rest'

def Abs.tick (pend : Bool) (A : Abs) : Abs :=
  { A with
    age := match A.age with | some n => if n + 1 < 16 then some (n + 1) else none | none => none
    hot := if A.nmiOn then 2 else A.hot - 1
    pend := pend }

/-- The state after a group of runs that end at the same place. -/
def Abs.after (A : Abs) (d : Dep) (o : Out) (G : List Out) : Option Abs := do
  let ws := o.log.norm
  let rest := G.map fun g => g.log.norm
  guard (G.all fun g => g.regs.sp == o.regs.sp && g.regs.pc == o.regs.pc)
  guard (rest.all fun l => l.map (·.1) == ws.map (·.1))
  let m := d.rps ||| d.wps
  let diff := G.foldl (fun acc g => acc ||| ((g.regs.ps ^^^ o.regs.ps) &&& m)) 0
  let A1 : Abs := { A with
    a := if d.ra || d.wa then AV.ofSet o.regs.a (G.foldl (fun s g => s.insert g.regs.a) (.single o.regs.a)) else A.a
    x := if d.rx || d.wx then AV.ofSet o.regs.x (G.foldl (fun s g => s.insert g.regs.x) (.single o.regs.x)) else A.x
    y := if d.ry || d.wy then AV.ofSet o.regs.y (G.foldl (fun s g => s.insert g.regs.y) (.single o.regs.y)) else A.y
    sp := o.regs.sp
    pc := o.regs.pc
    ps := (A.ps &&& ~~~m) ||| (o.regs.ps &&& m)
    psU := (A.psU &&& ~~~m) ||| diff }
  let A2 := o.picks.foldl (fun A p => A.setKnown p.1 p.2) A1
  A2.applyWrites ws (rest.map fun l => l.map (·.2))

/-- Sort runs into groups: same program counter, same assumed bytes, same new flags. -/
def groupOuts (d : Dep) (outs : List Out) : List (Out × List Out) :=
  outs.foldl (fun gs o =>
    let rec ins : List (Out × List Out) → List (Out × List Out)
      | [] => [(o, [o])]
      | (h, G) :: t =>
        if h.regs.pc == o.regs.pc && (h.regs.ps ^^^ o.regs.ps) &&& d.wps == 0 && h.picks == o.picks
        then (h, o :: G) :: t else (h, G) :: ins t
    ins gs) []

/-- All runs of `p` from this state. -/
def Abs.runs {α} (rom : ByteArray) (A : Abs) (d : Dep) (nmi : Option Bool) (p : Prog α) (pc : UInt16) : Option (List Out) :=
  ((A.variants d pc).foldlM (fun st r => A.walk rom nmi (if d.pure then Abs.pureBudget else Abs.budget) p r [] [] [] st)
    ([], 0)).map (·.1)

/-- Is the I flag known to be set? -/
def Abs.iSet (A : Abs) : Bool := A.psU &&& 0x04 == 0 && A.ps &&& 0x04 != 0

/-- An NMI may follow the instruction that starts here. -/
def Abs.canNmi (A : Abs) : Bool := A.armed || (decide (0 < A.hot) && A.age.isNone)

/-- The states after the interrupt sequence. -/
def Abs.nmi (rom : ByteArray) (B : Abs) : Option (List Abs) := do
  let outs ← B.runs rom Dep.irq (some true) Cpu.irq B.pc
  let succs ← (groupOuts Dep.irq outs).mapM fun (o, G) => B.after Dep.irq o G
  return succs.map fun C => { C with armed := false, age := some 0, nmisMin := C.nmisMin + 1, pend := false }

/-- One instruction: states that cover everything it can lead to. `none`: the analyser
cannot tell. -/
def Abs.step (rom : ByteArray) (A : Abs) : Option (List Abs) := do
  guard (A.pc ≥ 0x8000 && A.iSet)
  let op := rom[(A.pc.toNat - 0x8000) % rom.size]!
  let d ← depOf op
  let succs ← match A.runs rom d none (Cpu.body op) (A.pc + 1) with
    | some outs => (groupOuts d outs).mapM fun (o, G) => A.after d o G
    | none =>
      if d.pure then
        some [{ A with
          a := if d.wa then AV.any else A.a
          x := if d.wx then AV.any else A.x
          y := if d.wy then AV.any else A.y
          pc := A.pc + d.len
          psU := A.psU ||| d.wps }]
      else none
  let succs := succs.map (Abs.tick A.canNmi)
  guard (succs.all Abs.iSet)
  if A.pend then
    return succs ++ (← A.nmi rom)
  else return succs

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
    else if ta == 0 then B.sets[tb.toNat - 3]!.mem A.ram[i]!
    else if ta < 3 then false
    else A.sets[ta.toNat - 3]!.subset B.sets[tb.toNat - 3]!

/-- Every state of `A` is a state of `B`. -/
def Abs.sub (A B : Abs) : Bool :=
  A.pc == B.pc && A.sp == B.sp && A.nmiOn == B.nmiOn && A.armed == B.armed && A.hot == B.hot && A.pend == B.pend &&
  (B.age.isNone || A.age == B.age) && decide (B.nmisMin ≤ A.nmisMin) &&
  A.a.sub B.a && A.x.sub B.x && A.y.sub B.y &&
  A.psU &&& ~~~B.psU == 0 && (A.ps ^^^ B.ps) &&& ~~~B.psU == 0 &&
  allBelow (A.cellSub B) 2048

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
    nmisMin := min A.nmisMin B.nmisMin }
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

/-- Does the state enter the routine the way the summary assumes? -/
def Summary.applies (U : Summary) (A : Abs) : Bool :=
  let E := U.entry
  A.pc == E.pc && A.sp == E.sp && A.nmiOn == E.nmiOn && A.armed == E.armed && A.hot == E.hot &&
  A.pend == E.pend && E.age.isNone &&
  A.a.sub E.a && A.x.sub E.x && A.y.sub E.y &&
  A.psU &&& ~~~E.psU == 0 && (A.ps ^^^ E.ps) &&& ~~~E.psU == 0 &&
  allBelow (fun i =>
    let t := E.tag[i]!
    if t == 2 then true else if t == 0 then A.tag[i]! == 0 && A.ram[i]! == E.ram[i]! else false) 2048

/-- The state after the routine: what the summary's exit says, and the caller's own bytes
where the routine touched nothing. -/
def Summary.apply (U : Summary) (A : Abs) : Abs :=
  let X := U.exit
  let B : Abs := { A with
    a := X.a, x := X.x, y := X.y, sp := X.sp, pc := X.pc, ps := X.ps, psU := X.psU,
    nmiOn := X.nmiOn, armed := X.armed, hot := X.hot, age := none, pend := X.pend }
  foldBelow (fun B i =>
    let t := X.tag[i]!
    if t == 2 then B
    else if t == 0 then B.setKnown i X.ram[i]!
    else if t == 1 then { B with tag := B.tag.set! i 1 }
    else B.setCell i X.ram[i]! X.sets[t.toNat - 3]!) 2048 B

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
    if A.nmisMin > R.limit then true
    else R.ok A && (
      if R.stop A then exits.any A.sub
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

end NES
