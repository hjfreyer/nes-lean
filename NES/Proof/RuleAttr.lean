import Lean

/-- The opcode rules of `NES/Proof/Rules.lean`: what one instruction does to a bare machine. -/
register_simp_attr nes_rule

/-! Literal folding that `simp only` does not do by itself. Each step carries a proof, so
that it also works inside the side condition of a rule. -/

open Lean Meta Simp

private def litStep (e e' : Expr) : SimpM Step := do
  return .done { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e')) }

/-- `(n : UInt8).toUInt16` for a literal `n`. -/
simproc reduceToUInt16 (UInt8.toUInt16 _) := fun e => do
  let_expr UInt8.toUInt16 x := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt8 | return .continue
  litStep e (toExpr (UInt8.ofNat n).toUInt16)

/-- `(n : UInt16).toUInt8` for a literal `n`. -/
simproc reduceToUInt8 (UInt16.toUInt8 _) := fun e => do
  let_expr UInt16.toUInt8 x := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt16 | return .continue
  litStep e (toExpr (UInt16.ofNat n).toUInt8)

/-- `m = n` for `UInt16` literals. -/
simproc reduceEqU16 ((_ : UInt16) = _) := fun e => do
  let_expr Eq _ x y := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt16 | return .continue
  let some (m, _) ← getOfNatValue? y ``UInt16 | return .continue
  evalPropStep e (n % 65536 == m % 65536)

/-- `m = n` for `UInt8` literals. -/
simproc reduceEqU8 ((_ : UInt8) = _) := fun e => do
  let_expr Eq _ x y := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt8 | return .continue
  let some (m, _) ← getOfNatValue? y ``UInt8 | return .continue
  evalPropStep e (n % 256 == m % 256)

private def binLit (ty : Name) (e : Expr) (op : Nat → Nat → Nat) (mk : Nat → Expr) : SimpM Step := do
  unless e.isAppOfArity e.getAppFn.constName! 6 do return .continue
  let some (n, _) ← getOfNatValue? e.appFn!.appArg! ty | return .continue
  let some (m, _) ← getOfNatValue? e.appArg! ty | return .continue
  litStep e (mk (op n m))

private def u16 (n : Nat) : Expr := toExpr (UInt16.ofNat n)
private def u8 (n : Nat) : Expr := toExpr (UInt8.ofNat n)

simproc foldAnd16 ((_ &&& _ : UInt16)) := fun e => binLit ``UInt16 e (· &&& ·) u16
simproc foldOr16 ((_ ||| _ : UInt16)) := fun e => binLit ``UInt16 e (· ||| ·) u16
simproc foldAdd16 ((_ + _ : UInt16)) := fun e => binLit ``UInt16 e (· + ·) u16
simproc foldSub16 ((_ - _ : UInt16)) := fun e => binLit ``UInt16 e (fun n m => n + 65536 - m % 65536) u16
simproc foldShl16 ((_ <<< _ : UInt16)) := fun e => binLit ``UInt16 e (fun n m => n <<< (m % 16)) u16
simproc foldShr16 ((_ >>> _ : UInt16)) := fun e => binLit ``UInt16 e (fun n m => (n % 65536) >>> (m % 16)) u16
simproc foldAnd8 ((_ &&& _ : UInt8)) := fun e => binLit ``UInt8 e (· &&& ·) u8
simproc foldOr8 ((_ ||| _ : UInt8)) := fun e => binLit ``UInt8 e (· ||| ·) u8
simproc foldAdd8 ((_ + _ : UInt8)) := fun e => binLit ``UInt8 e (· + ·) u8
simproc foldSub8 ((_ - _ : UInt8)) := fun e => binLit ``UInt8 e (fun n m => n + 256 - m % 256) u8
simproc foldShl8 ((_ <<< _ : UInt8)) := fun e => binLit ``UInt8 e (fun n m => n <<< (m % 8)) u8
simproc foldShr8 ((_ >>> _ : UInt8)) := fun e => binLit ``UInt8 e (fun n m => (n % 256) >>> (m % 8)) u8

/-- `(n : UInt16).toNat` for a literal `n`. -/
simproc foldToNat16 (UInt16.toNat _) := fun e => do
  let_expr UInt16.toNat x := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt16 | return .continue
  litStep e (mkNatLit (n % 65536))

/-- `(n : UInt8).toNat` for a literal `n`. -/
simproc foldToNat8 (UInt8.toNat _) := fun e => do
  let_expr UInt8.toNat x := e | return .continue
  let some (n, _) ← getOfNatValue? x ``UInt8 | return .continue
  litStep e (mkNatLit (n % 256))
