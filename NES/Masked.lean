import Std.Tactic.BVDecide

/-!
# Bytes and bits that are only partly known

The first piece of teaching the model about uncertainty. A `MByte` is a byte together
with a mask saying which of its bits are unknown; a `MBit` is the same for one bit.
`m.Has b` says the real byte `b` is one of those `m` stands for. An ordinary byte is the
case with nothing unknown.

Each operation here comes with its soundness lemma: if the inputs stand for the real
operands, the result stands for the real result. The point of working bit by bit is
that information passes through code that neither looks at it nor changes it. A value
whose Start bit is known to be clear keeps that bit known through shifts, rotates and
masks, even when its other seven bits are unknown.

Nothing in the console uses these yet.
-/

namespace NES

/-- A bit that may be unknown. `val` is `false` when it is. -/
structure MBit where
  val : Bool := false
  unk : Bool := false
  deriving DecidableEq, Inhabited, Repr

namespace MBit

/-- The real bit `b` is one of those `m` stands for. -/
def Has (m : MBit) (b : Bool) : Prop := (b && !m.unk) = m.val

instance (m : MBit) (b : Bool) : Decidable (m.Has b) := by unfold Has; infer_instance

def ofBool (b : Bool) : MBit := ⟨b, false⟩

def top : MBit := ⟨false, true⟩

def not (m : MBit) : MBit := ⟨!m.val && !m.unk, m.unk⟩

theorem ofBool_has (b : Bool) : (ofBool b).Has b := by simp [Has, ofBool]

theorem top_has (b : Bool) : top.Has b := by simp [Has, top]

/-- If nothing is unknown, the bit is its value. -/
theorem eq_of_known {m : MBit} {b : Bool} (h : m.Has b) (hk : m.unk = false) : b = m.val := by
  simp_all [Has]

end MBit

/-- A byte some of whose bits may be unknown. Bit `i` of `unk` is set when bit `i` is
unknown; `val` is 0 there. -/
structure MByte where
  val : UInt8 := 0
  unk : UInt8 := 0
  deriving DecidableEq, Inhabited, Repr

namespace MByte

/-- The real byte `b` is one of those `m` stands for. -/
def Has (m : MByte) (b : UInt8) : Prop := b &&& ~~~m.unk = m.val

instance (m : MByte) (b : UInt8) : Decidable (m.Has b) := by unfold Has; infer_instance

def ofByte (b : UInt8) : MByte := ⟨b, 0⟩

def top : MByte := ⟨0, 0xFF⟩

/-- Is every bit known? -/
def known (m : MByte) : Bool := m.unk == 0

/-! ## Bitwise operations -/

/-- A known 0 on either side makes the result bit a known 0. -/
def and (a b : MByte) : MByte :=
  let unk := (a.unk ||| b.unk) &&& ~~~(~~~a.val &&& ~~~a.unk) &&& ~~~(~~~b.val &&& ~~~b.unk)
  ⟨a.val &&& b.val, unk⟩

/-- A known 1 on either side makes the result bit a known 1. -/
def or (a b : MByte) : MByte :=
  ⟨a.val ||| b.val, (a.unk ||| b.unk) &&& ~~~(a.val ||| b.val)⟩

def xor (a b : MByte) : MByte :=
  ⟨(a.val ^^^ b.val) &&& ~~~(a.unk ||| b.unk), a.unk ||| b.unk⟩

def not (a : MByte) : MByte := ⟨~~~a.val &&& ~~~a.unk, a.unk⟩

/-- Bit `i` (0 to 7). -/
def bit (a : MByte) (i : UInt8) : MBit :=
  ⟨(a.val >>> i) &&& 1 == 1, (a.unk >>> i) &&& 1 == 1⟩

/-- Shift left, with `c` coming in at bit 0. Returns the result and the bit shifted out. -/
def shl (a : MByte) (c : MBit) : MByte × MBit :=
  (⟨(a.val <<< 1) ||| (if c.val then 1 else 0), (a.unk <<< 1) ||| (if c.unk then 1 else 0)⟩,
   a.bit 7)

/-- Shift right, with `c` coming in at bit 7. Returns the result and the bit shifted out. -/
def shr (a : MByte) (c : MBit) : MByte × MBit :=
  (⟨(a.val >>> 1) ||| (if c.val then 0x80 else 0), (a.unk >>> 1) ||| (if c.unk then 0x80 else 0)⟩,
   a.bit 0)

/-! ## Arithmetic -/

/-- `a + b + c`. Exact when everything is known. Otherwise the bits below the lowest
unknown input bit are still right, and the rest, with the carry out, are unknown. -/
def adc (a b : MByte) (c : MBit) : MByte × MBit :=
  let u := a.unk ||| b.unk ||| (if c.unk then 1 else 0)
  let sum := a.val.toUInt16 + b.val.toUInt16 + (if c.val then 1 else 0)
  if u == 0 then (⟨sum.toUInt8, 0⟩, ⟨sum >= 0x100, false⟩)
  else
    let low := (u &&& (0 - u)) - 1
    (⟨sum.toUInt8 &&& low, ~~~low⟩, MBit.top)

/-- Is the byte zero? Known to be non-zero as soon as one known bit is set. -/
def isZero (a : MByte) : MBit :=
  if a.val == 0 then (if a.unk == 0 then ⟨true, false⟩ else MBit.top) else ⟨false, false⟩

/-- The least informative byte that stands for everything `a` and `b` do. -/
def join (a b : MByte) : MByte :=
  let unk := a.unk ||| b.unk ||| (a.val ^^^ b.val)
  ⟨a.val &&& ~~~unk, unk⟩

/-- A byte from its value and a mask of unknown bits. -/
def ofMask (v unk : UInt8) : MByte := ⟨v &&& ~~~unk, unk⟩

/-- Replace the bits in `flag` by `b` (used for the status flags). -/
def setBit (a : MByte) (flag : UInt8) (b : MBit) : MByte :=
  ⟨(a.val &&& ~~~flag) ||| (if b.val then flag else 0),
   (a.unk &&& ~~~flag) ||| (if b.unk then flag else 0)⟩

/-- Is any bit of `flag` set? Meant for a single-bit `flag`. -/
def test (a : MByte) (flag : UInt8) : MBit :=
  if a.val &&& flag == 0 then (if a.unk &&& flag == 0 then ⟨false, false⟩ else MBit.top)
  else ⟨true, false⟩

/-- `a - b`, with the carry out the 6502 way: set when there is no borrow. -/
def sub (a b : MByte) : MByte × MBit := a.adc b.not ⟨true, false⟩

def inc (a : MByte) : MByte := (a.adc (ofByte 0) ⟨true, false⟩).1

def dec (a : MByte) : MByte := (a.adc (ofByte 0xFF) ⟨false, false⟩).1

/-! ## Soundness -/

theorem ofByte_has (b : UInt8) : (ofByte b).Has b := by simp [Has, ofByte]

theorem top_has (b : UInt8) : top.Has b := by simp [Has, top]

/-- If nothing is unknown, the byte is its value. -/
theorem eq_of_known {m : MByte} {b : UInt8} (h : m.Has b) (hk : m.known = true) : b = m.val := by
  simp only [Has, known, beq_iff_eq] at *
  bv_decide

theorem and_has {a b : MByte} {x y : UInt8} (ha : a.Has x) (hb : b.Has y) :
    (a.and b).Has (x &&& y) := by
  simp only [Has, and] at *
  bv_decide

theorem or_has {a b : MByte} {x y : UInt8} (ha : a.Has x) (hb : b.Has y) :
    (a.or b).Has (x ||| y) := by
  simp only [Has, or] at *
  bv_decide

theorem xor_has {a b : MByte} {x y : UInt8} (ha : a.Has x) (hb : b.Has y) :
    (a.xor b).Has (x ^^^ y) := by
  simp only [Has, xor] at *
  bv_decide

theorem not_has {a : MByte} {x : UInt8} (ha : a.Has x) : a.not.Has (~~~x) := by
  simp only [Has, not] at *
  bv_decide

theorem bit_has {a : MByte} {x : UInt8} (ha : a.Has x) (i : UInt8) (hi : i < 8) :
    (a.bit i).Has ((x >>> i) &&& 1 == 1) := by
  simp only [Has, MBit.Has, bit] at *
  bv_decide

theorem shl_has {a : MByte} {c : MBit} {x : UInt8} {k : Bool} (ha : a.Has x) (hc : c.Has k) :
    (a.shl c).1.Has ((x <<< 1) ||| (if k then 1 else 0)) ∧ (a.shl c).2.Has ((x >>> 7) &&& 1 == 1) := by
  simp only [Has, MBit.Has, shl, bit] at *
  bv_decide

theorem shr_has {a : MByte} {c : MBit} {x : UInt8} {k : Bool} (ha : a.Has x) (hc : c.Has k) :
    (a.shr c).1.Has ((x >>> 1) ||| (if k then 0x80 else 0)) ∧ (a.shr c).2.Has (x &&& 1 == 1) := by
  simp only [Has, MBit.Has, shr, bit] at *
  bv_decide

theorem adc_has {a b : MByte} {c : MBit} {x y : UInt8} {k : Bool}
    (ha : a.Has x) (hb : b.Has y) (hc : c.Has k) :
    (a.adc b c).1.Has (x + y + (if k then 1 else 0)) ∧
    (a.adc b c).2.Has (x.toUInt16 + y.toUInt16 + (if k then 1 else 0) >= 0x100) := by
  by_cases hu : (a.unk ||| b.unk ||| (if c.unk then 1 else 0)) == 0
  · have hu' : (a.unk ||| b.unk ||| (if c.unk then 1 else 0)) = 0 := by simpa using hu
    simp only [Has, MBit.Has, adc, hu, ↓reduceIte] at *
    bv_decide
  · simp only [Has, MBit.Has, adc, hu, MBit.top, Bool.false_eq_true, ↓reduceIte] at *
    bv_decide

theorem isZero_has {a : MByte} {x : UInt8} (ha : a.Has x) : a.isZero.Has (x == 0) := by
  simp only [Has, MBit.Has, isZero, MBit.top] at *
  split
  · split <;> bv_decide
  · bv_decide

theorem join_has_left {a b : MByte} {x : UInt8} (ha : a.Has x) : (a.join b).Has x := by
  simp only [Has, join] at *
  bv_decide

theorem join_has_right {a b : MByte} {x : UInt8} (hb : b.Has x) : (a.join b).Has x := by
  simp only [Has, join] at *
  bv_decide

theorem ofMask_has (v unk : UInt8) : (ofMask v unk).Has v := by simp [Has, ofMask]

theorem setBit_has {a : MByte} {b : MBit} {x : UInt8} {k : Bool} (flag : UInt8)
    (ha : a.Has x) (hb : b.Has k) :
    (a.setBit flag b).Has ((x &&& ~~~flag) ||| (if k then flag else 0)) := by
  simp only [Has, MBit.Has, setBit] at *
  bv_decide

theorem test_has {a : MByte} {x : UInt8} (flag : UInt8) (ha : a.Has x) :
    (a.test flag).Has (x &&& flag != 0) := by
  simp only [Has, MBit.Has, test, MBit.top, bne] at *
  split
  · split <;> bv_decide
  · bv_decide

/-- The example the whole design is for: a controller reading with Start (bit 3) known
clear and everything else unknown keeps that knowledge when masked with $08, so the
game's "is Start held" test has a known answer. -/
example : ((MByte.mk 0 0xF7).and (ofByte 0x08)).isZero = ⟨true, false⟩ := by decide

end MByte

end NES
