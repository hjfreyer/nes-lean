import NES.Console

/-! # Consoles with unknown bits

A `Partial` is a concrete console together with masks that mark bits of RAM and of the
registers as unknown. It stands for a set of consoles: every way of filling in the
unknown bits. Its bits under the masks are kept at zero.

`Partial.step` runs one instruction on that set. It does not interpret instructions
abstractly. It runs the real instruction on every filling-in of the unknown bits the
instruction touches (the registers, and each RAM byte at the moment it is read), checks
that the results agree everywhere outside RAM and the registers, and folds them back into
one console and masks. An instruction that touches nothing unknown is run once. -/

namespace NES

local macro_rules | `($x <<< $y) => `(binop% HShiftLeft.hShiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(binop% HShiftRight.hShiftRight $x $y)

/-- All bytes whose set bits lie inside `mask`. -/
def subsets (mask : UInt8) : List UInt8 :=
  (List.range 8).foldl (fun acc i =>
    let bit : UInt8 := 1 <<< i.toUInt8
    if mask &&& bit != 0 then acc ++ acc.map (· ||| bit) else acc) [0]

/-- A RAM-sized array of zeros. -/
def zeroRam : ByteArray := ByteArray.mk (Array.replicate 0x800 0)

/-- Which bits are unknown. -/
structure Masks where
  ram : ByteArray := zeroRam
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  ps : UInt8 := 0
  /-- the last value on the bus -/
  bus : UInt8 := 0
  deriving Inhabited, DecidableEq

structure Partial where
  c : Console
  m : Masks := {}
  /-- the buttons the pads hold are unknown: the controller ports must not be used -/
  padsUnknown : Bool := false
  deriving Inhabited

namespace Prog

/-- Run a program on the console, forking wherever it reads a RAM byte with unknown bits.
In each fork that byte is filled in, so reading it again gives the same value. -/
def runF {α} (padsUnknown busUnknown : Bool) : Prog α → Console → ByteArray → List (α × Console × ByteArray)
  | .done a, c, m => [(a, c, m)]
  | .getRegs k, c, m =>
    (k { a := c.cpu.a, x := c.cpu.x, y := c.cpu.y, sp := c.cpu.sp, pc := c.cpu.pc, ps := c.cpu.ps }).runF padsUnknown busUnknown c m
  | .setRegs r k, c, m =>
    (k ()).runF padsUnknown busUnknown { c with cpu := { c.cpu with a := r.a, x := r.x, y := r.y, sp := r.sp, pc := r.pc, ps := r.ps } } m
  | .read addr k, c, m =>
    -- an OAM DMA copies a page of RAM to the PPU behind the program's back
    let dmaPage := c.cpu.spriteDmaOffset.toNat * 0x100
    if c.cpu.needHalt && c.cpu.spriteDmaTransfer &&
        (c.cpu.spriteDmaOffset >= 0x20 || (List.range 0x100).any fun j => m[(dmaPage + j) % 0x800]! != 0) then []
    else if padsUnknown && (addr == 0x4016 || addr == 0x4017) then []
    -- an unknown value on the bus must not be read back: unmapped addresses, the pads, a DMA
    else if busUnknown && ((addr >= 0x4000 && addr < 0x8000) || c.cpu.needHalt) then []
    else
    let (v, c) := Cpu.memoryRead addr c
    let i := (addr &&& 0x07FF).toNat
    if addr < 0x2000 && m[i]! != 0 then
      let unk := m[i]!
      let m := m.set! i 0
      (subsets unk).flatMap fun u =>
        let v := (v &&& ~~~unk) ||| u
        (k v).runF padsUnknown false { c with mem := { c.mem with internalRam := c.mem.internalRam.set! i v, openBus := v } } m
    else (k v).runF padsUnknown false c m
  | .write addr v k, c, m =>
    if padsUnknown && addr == 0x4016 then [] else
    let c := (Cpu.memoryWrite addr v c).2
    (k ()).runF padsUnknown false c (if addr < 0x2000 then m.set! (addr &&& 0x07FF).toNat 0 else m)
  | .cycle k, c, m => (k c.cpu.cycleCount).runF padsUnknown busUnknown c m
  | .takeNmi k, c, m => let (b, c) := Cpu.pollNmi c; (k b).runF padsUnknown busUnknown c m
  | .quirk q k, c, m =>
    let c := match q with
      | .branch => { c with cpu := if c.cpu.runIrq && !c.cpu.prevRunIrq then { c.cpu with runIrq := false } else c.cpu }
      | .afterBrk => { c with cpu := { c.cpu with prevNeedNmi := false } }
      | .jam => { c with cpu := { c.cpu with prevRunIrq := false, prevNeedNmi := false } }
    (k ()).runF padsUnknown busUnknown c m

end Prog

namespace Partial

/-- Forget which buttons are held. -/
def blankPads (c : Console) : Console :=
  { c with ctl := { c.ctl with next := {}, pad1 := { c.ctl.pad1 with pressed := 0 }, pad2 := { c.ctl.pad2 with pressed := 0 } } }

/-- The console with RAM and the registers blanked: what all fillings-in must share. -/
def frame (c : Console) : Console :=
  { c with
    cpu := { c.cpu with a := 0, x := 0, y := 0, ps := 0 }
    mem := { c.mem with internalRam := ByteArray.empty, openBus := 0 }
    ctl := { c.ctl with next := {}, pad1 := { c.ctl.pad1 with pressed := 0 }, pad2 := { c.ctl.pad2 with pressed := 0 } } }

/-- Fold the bytes of two RAMs: bits that differ become unknown. -/
def joinRam (r1 m1 r2 m2 : ByteArray) : ByteArray × ByteArray := Id.run do
  if r1 == r2 && m1 == m2 then return (r1, m1)
  let mut r := r1
  let mut m := m1
  for i in [0:0x800] do
    let u := m1[i]! ||| m2[i]! ||| (r1[i]! ^^^ r2[i]!)
    if u != 0 then
      r := r.set! i (r1[i]! &&& ~~~u)
      m := m.set! i u
  return (r, m)

/-- Fold two partial consoles into one that stands for both, if they agree outside RAM
and the registers. -/
def join (p q : Partial) : Option Partial :=
  if frame p.c == frame q.c then
    let j (v1 u1 v2 u2 : UInt8) : UInt8 × UInt8 :=
      let u := u1 ||| u2 ||| (v1 ^^^ v2)
      (v1 &&& ~~~u, u)
    let (ram, rm) := joinRam p.c.mem.internalRam p.m.ram q.c.mem.internalRam q.m.ram
    let (a, ma) := j p.c.cpu.a p.m.a q.c.cpu.a q.m.a
    let (x, mx) := j p.c.cpu.x p.m.x q.c.cpu.x q.m.x
    let (y, my) := j p.c.cpu.y p.m.y q.c.cpu.y q.m.y
    let (ps, mps) := j p.c.cpu.ps p.m.ps q.c.cpu.ps q.m.ps
    let (bus, mbus) := j p.c.mem.openBus p.m.bus q.c.mem.openBus q.m.bus
    some {
      c := { p.c with
        cpu := { p.c.cpu with a := a, x := x, y := y, ps := ps }
        mem := { p.c.mem with internalRam := ram, openBus := bus } }
      m := { ram := rm, a := ma, x := mx, y := my, ps := mps, bus := mbus }
      padsUnknown := p.padsUnknown || q.padsUnknown }
  else none

def joinAll : List Partial → Option Partial
  | [] => none
  | p :: rest => rest.foldlM join p

/-- Does the next instruction (or the interrupt sequence) see the open bus? Only reads of
unmapped addresses and of the controller ports do, so an unknown bus value is refused
there by `step` staying conservative: it is filled in like a register. -/
def fillings (p : Partial) : List Console :=
  (subsets p.m.a).flatMap fun a => (subsets p.m.x).flatMap fun x => (subsets p.m.y).flatMap fun y =>
    (subsets p.m.ps).map fun ps =>
      { p.c with
        cpu := { p.c.cpu with a := p.c.cpu.a ||| a, x := p.c.cpu.x ||| x, y := p.c.cpu.y ||| y, ps := p.c.cpu.ps ||| ps } }

/-- One instruction, and the interrupt sequence if one is due (`Cpu.exec`), on every
console the partial console stands for. `none` if the results do not agree outside RAM and
the registers. -/
def step : Partial → Option Partial
  | ⟨c, m, pads⟩ =>
    let tail (out : Unit × Console × ByteArray) : List Partial :=
      let (_, c, m) := out
      if c.cpu.prevRunIrq || c.cpu.prevNeedNmi then
        (Cpu.irq.runF pads false c m).map fun (_, c, m) => ({ c := c, m := { ram := m }, padsUnknown := pads } : Partial)
      else [{ c := c, m := { ram := m }, padsUnknown := pads }]
    let outs :=
      if m.a == 0 && m.x == 0 && m.y == 0 && m.ps == 0 then
        (Cpu.instr.runF pads (m.bus != 0) c m.ram).flatMap tail
      else
        (fillings ⟨c, m, pads⟩).flatMap fun c => (Cpu.instr.runF pads (m.bus != 0) c m.ram).flatMap tail
    match outs with
    | [q] => some q
    | _ => joinAll outs

/-- Step until `stop` holds. Also returns the fuel left over. -/
def runUntil (stop : Console → Bool) : Nat → Partial → Option (Partial × Nat)
  | 0, _ => none
  | fuel + 1, p => if stop p.c then some (p, fuel + 1) else (step p).bind (runUntil stop fuel)

/-- One frame in which pad 1 holds any one of `buttons`. The frame is run once, with the
pads unusable, until the program reaches `forkPc` (the call of the routine that reads the
pads). There each choice of buttons is run on its own until `joinPc` (the return from that
routine), where all of them must agree outside RAM and the registers. From there the
frame continues once, again with the pads unusable. The three stretches share the 40000
instructions that `Console.runFrame` allows a frame; the slowest fork counts. -/
def frameAny (buttons : List UInt8) (forkPc joinPc : UInt16) (p : Partial) : Option Partial := do
  let f0 := p.c.ppu.frameCount
  -- what the pads may hold when the routine runs: this frame's buttons, or, if they have
  -- not been sampled yet, what they held before
  let held := if p.padsUnknown then buttons else p.c.ctl.pad1.pressed :: buttons
  let (p1, fuel1) ← runUntil (fun c => c.ppu.frameCount != f0 || c.cpu.pc == forkPc) 40000
    { c := blankPads p.c, m := p.m, padsUnknown := true }
  let e ←
    if p1.c.ppu.frameCount != f0 then pure p1
    else do
      let forks ← held.mapM fun b =>
        (let c0 : Console := { p1.c with ctl := { p1.c.ctl with next := { pad1 := b }, pad1 := { p1.c.ctl.pad1 with pressed := b } } }
         -- the pads must not be sampled while a fork runs: it holds one set of buttons throughout
         (runUntil (fun c => c.ppu.frameCount != f0 || c.cpu.pc == joinPc) fuel1
           ({ c := c0, m := p1.m, padsUnknown := false } : Partial)).filter
             fun q => q.1.c.ctl.pollCounter == p1.c.ctl.pollCounter)
      let j ← joinAll (forks.map (·.1))
      let fuel2 := forks.foldl (fun f q => min f q.2) fuel1
      let (e, _) ← runUntil (fun c => c.ppu.frameCount != f0) fuel2 { c := blankPads j.c, m := j.m, padsUnknown := true }
      pure e
  return { e with c := (Apu.endFrame e.c).2 }

/-- `n` frames in a row, each with any choice of buttons, checking `ok` after each. -/
def framesAny (buttons : List UInt8) (forkPc joinPc : UInt16) (ok : Partial → Bool) : Nat → Partial → Option Partial
  | 0, p => some p
  | n + 1, p =>
    match frameAny buttons forkPc joinPc p with
    | none => none
    | some q => if ok q then framesAny buttons forkPc joinPc ok n q else none

/-! ## What a partial console stands for -/

/-- `s` is one of the consoles `p` stands for: it agrees with `p.c` outside RAM, the
registers and the pads' buttons, and on every bit of RAM and the registers that is not
marked unknown. If the pads are unknown, pad 1 holds one of `buttons`. -/
def Has (buttons : List UInt8) (p : Partial) (s : Console) : Prop :=
  frame s = frame p.c ∧
  s.mem.internalRam.size = 0x800 ∧
  (∀ i, i < 0x800 → s.mem.internalRam[i]! &&& ~~~p.m.ram[i]! = p.c.mem.internalRam[i]!) ∧
  s.cpu.a &&& ~~~p.m.a = p.c.cpu.a ∧ s.cpu.x &&& ~~~p.m.x = p.c.cpu.x ∧
  s.cpu.y &&& ~~~p.m.y = p.c.cpu.y ∧ s.cpu.ps &&& ~~~p.m.ps = p.c.cpu.ps ∧
  s.mem.openBus &&& ~~~p.m.bus = p.c.mem.openBus ∧
  s.ctl.pad2.pressed = p.c.ctl.pad2.pressed ∧
  (if p.padsUnknown then s.ctl.pad1.pressed ∈ buttons else s.ctl.pad1.pressed = p.c.ctl.pad1.pressed)

/-- Soundness of `frameAny`: if `s` is one of the consoles `p` stands for, then after a
real frame with any of the allowed buttons held on pad 1 (and nothing on pad 2), it is one
of the consoles the result stands for.

Not proved yet. The argument: `Prog.runF` on a filling-in of `p` that agrees with `s` does
what `Prog.run` does on `s` (by induction over the program, like `Prog.run_bare`); `join`
keeps every console of both arguments; and between the pads being sampled and the fork,
and after the join, the pads are not used (`runF` refuses). -/
theorem frameAny_sound (buttons : List UInt8) (forkPc joinPc : UInt16) (p p' : Partial)
    (h : frameAny buttons forkPc joinPc p = some p') (s : Console) (hs : Has buttons p s)
    (b : UInt8) (hb : b ∈ buttons) (hpad2 : p.c.ctl.pad2.pressed = 0) :
    Has buttons p' (Console.runFrame { pad1 := b } s) ∧ p'.c.ctl.pad2.pressed = 0 := by
  sorry

theorem zeros_get (n i : Nat) (hi : i < n) : (ByteArray.mk (Array.replicate n (0 : UInt8)))[i]! = 0 := by
  have hs : i < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := by simp [ByteArray.size, hi]
  rw [getElem!_pos _ i hs]
  simp [ByteArray.getElem_eq_getElem_data]

/-- A console is one of the consoles its own exact description stands for. -/
theorem Has.self (buttons : List UInt8) (c : Console) (h : c.mem.internalRam.size = 0x800) :
    Has buttons { c := c } c := by
  refine ⟨rfl, h, ?_, by simp, by simp, by simp, by simp, by simp, rfl, by simp⟩
  intro i hi
  have : zeroRam[i]! = 0 := by unfold zeroRam; exact zeros_get _ i hi
  simp [this]

/-- Play frames with the given buttons on pad 1. -/
def _root_.NES.Console.play (s : Console) (pads : List UInt8) : Console :=
  pads.foldl (fun s b => Console.runFrame { pad1 := b } s) s

theorem _root_.NES.Console.play_nil (s : Console) : s.play [] = s := rfl
theorem _root_.NES.Console.play_cons (s : Console) (b : UInt8) (r : List UInt8) :
    s.play (b :: r) = (Console.runFrame { pad1 := b } s).play r := rfl

/-- Soundness of `framesAny`: every real play of at most `n` frames with allowed buttons
is `good` after each frame, if `ok` on a partial console makes all its consoles `good`. -/
theorem framesAny_sound (buttons : List UInt8) (forkPc joinPc : UInt16) (ok : Partial → Bool)
    (good : Console → Prop) (hok : ∀ p s, Has buttons p s → ok p = true → good s) :
    ∀ (n : Nat) (p p' : Partial), framesAny buttons forkPc joinPc ok n p = some p' →
    p.c.ctl.pad2.pressed = 0 →
    ∀ (s : Console), Has buttons p s → ∀ (pads : List UInt8), (∀ b ∈ pads, b ∈ buttons) →
    0 < pads.length → pads.length ≤ n → good (s.play pads) := by
  intro n
  induction n with
  | zero => intro p p' _ _ s _ pads _ h0 hn; omega
  | succ n ih =>
    intro p p' h h2 s hs pads hpads h0 hn
    match pads, h0 with
    | b :: rest, _ =>
      simp only [framesAny] at h
      revert h
      generalize hq : frameAny buttons forkPc joinPc p = o
      intro h
      cases o with
      | none => cases h
      | some q =>
        have h : (if ok q = true then framesAny buttons forkPc joinPc ok n q else none) = some p' := h
        by_cases hokq : ok q = true
        · rw [if_pos hokq] at h
          have hb : b ∈ buttons := hpads b List.mem_cons_self
          obtain ⟨hq1, hq2⟩ := frameAny_sound buttons forkPc joinPc p q hq s hs b hb h2
          cases rest with
          | nil =>
            rw [Console.play_cons, Console.play_nil]
            exact hok q _ hq1 hokq
          | cons b2 rest2 =>
            rw [Console.play_cons]
            exact ih q p' h hq2 (Console.runFrame { pad1 := b } s) hq1 (b2 :: rest2)
              (fun x hx => hpads x (List.mem_cons_of_mem _ hx)) (Nat.succ_pos _) (Nat.le_of_succ_le_succ hn)
        · rw [if_neg hokq] at h
          cases h

end Partial

end NES
