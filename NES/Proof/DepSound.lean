import NES.Proof.Dep
import Std.Tactic.BVDecide

/-! # The dependency table is right

For every opcode the analyser accepts, `depOf` says which registers the instruction looks
at and which it may change. Here that is proved of the CPU model's own instruction trees:
two runs that start with registers agreeing where the table says the instruction looks
make the same reads and writes, and end with registers agreeing where the table says it
writes; what it does not write, it leaves alone. -/

namespace NES

/-- The registers `r'` agree with `r` wherever the instruction looks. -/
def Dep.agree (d : Dep) (r r' : Regs) : Prop :=
  r'.pc = r.pc ∧ r'.sp = r.sp ∧ (d.ra = true → r'.a = r.a) ∧ (d.rx = true → r'.x = r.x) ∧
  (d.ry = true → r'.y = r.y) ∧ r'.ps &&& d.rps = r.ps &&& d.rps

/-- After runs from `r` and `r'`: they agree on what was written, and the rest is as it
was. -/
def Dep.post (d : Dep) (r r' r1 r1' : Regs) : Prop :=
  r1'.pc = r1.pc ∧ r1'.sp = r1.sp ∧
  (if d.wa = true then r1'.a = r1.a else r1.a = r.a ∧ r1'.a = r'.a) ∧
  (if d.wx = true then r1'.x = r1.x else r1.x = r.x ∧ r1'.x = r'.x) ∧
  (if d.wy = true then r1'.y = r1.y else r1.y = r.y ∧ r1'.y = r'.y) ∧
  (r1'.ps ^^^ r1.ps) &&& d.wps = 0 ∧ (r1.ps ^^^ r.ps) &&& ~~~d.wps = 0 ∧ (r1'.ps ^^^ r'.ps) &&& ~~~d.wps = 0

/-- Two programs make the same bus accesses from registers `r` and `r'`, and end with
registers related by `Q`. -/
inductive Sim {α} (Q : Regs → Regs → Prop) : Regs → Prog α → Regs → Prog α → Prop
  | done {r r' : Regs} (a : α) : Q r r' → Sim Q r (.done a) r' (.done a)
  | getRegs {r r' : Regs} {f g : Regs → Prog α} : Sim Q r (f r) r' (g r') → Sim Q r (.getRegs f) r' (.getRegs g)
  | setRegs {r r' r1 r1' : Regs} {f g : Unit → Prog α} : Sim Q r1 (f ()) r1' (g ()) →
      Sim Q r (.setRegs r1 f) r' (.setRegs r1' g)
  | read {r r' : Regs} (addr : UInt16) {f g : UInt8 → Prog α} : (∀ v, Sim Q r (f v) r' (g v)) →
      Sim Q r (.read addr f) r' (.read addr g)
  | write {r r' : Regs} (addr : UInt16) (v : UInt8) {f g : Unit → Prog α} : Sim Q r (f ()) r' (g ()) →
      Sim Q r (.write addr v f) r' (.write addr v g)
  | takeNmi {r r' : Regs} {f g : Bool → Prog α} : (∀ b, Sim Q r (f b) r' (g b)) →
      Sim Q r (.takeNmi f) r' (.takeNmi g)
  | quirk {r r' : Regs} (q : Quirk) {f g : Unit → Prog α} : Sim Q r (f ()) r' (g ()) →
      Sim Q r (.quirk q f) r' (.quirk q g)

theorem Sim.ite {α} {Q : Regs → Regs → Prop} {r r' : Regs} {c c' : Prop} [Decidable c] [Decidable c']
    {p1 p2 q1 q2 : Prog α} (hc : c ↔ c') (h1 : c → Sim Q r p1 r' q1) (h2 : ¬c → Sim Q r p2 r' q2) :
    Sim Q r (if c then p1 else p2) r' (if c' then q1 else q2) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.mpr h'))]; exact h2 h

theorem Sim.write' {α} {Q : Regs → Regs → Prop} {r r' : Regs} {addr : UInt16} {v v' : UInt8} {f g : Unit → Prog α}
    (hv : v = v') (h : Sim Q r (f ()) r' (g ())) : Sim Q r (.write addr v f) r' (.write addr v' g) := by
  subst hv; exact .write addr v h

/-- A program writes nothing, and ends with registers satisfying `Q`. -/
inductive Quiet {α} (Q : Regs → Prop) : Regs → Prog α → Prop
  | done {r : Regs} (a : α) : Q r → Quiet Q r (.done a)
  | getRegs {r : Regs} {f : Regs → Prog α} : Quiet Q r (f r) → Quiet Q r (.getRegs f)
  | setRegs {r r1 : Regs} {f : Unit → Prog α} : Quiet Q r1 (f ()) → Quiet Q r (.setRegs r1 f)
  | read {r : Regs} (addr : UInt16) {f : UInt8 → Prog α} : (∀ v, Quiet Q r (f v)) → Quiet Q r (.read addr f)

theorem Quiet.ite {α} {Q : Regs → Prop} {r : Regs} {c : Prop} [Decidable c] {p1 p2 : Prog α}
    (h1 : c → Quiet Q r p1) (h2 : ¬c → Quiet Q r p2) : Quiet Q r (if c then p1 else p2) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

/-- What the table promises of a program. -/
structure Dep.Good (d : Dep) (p : Prog Unit) : Prop where
  sim : ∀ r r', d.agree r r' → Sim (d.post r r') r p r' p
  quiet : d.pure = true → ∀ r, Quiet (fun r1 => r1.pc = r.pc + (d.len - 1) ∧ r1.sp = r.sp) r p

theorem Prog.bind_ite {α β} (c : Prop) [Decidable c] (p q : Prog α) (k : α → Prog β) :
    (if c then p else q).bind k = if c then p.bind k else q.bind k := by
  split <;> rfl

theorem Prog.bind_assoc {α β γ} (p : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | done a => rfl
  | getRegs k ih => simp only [Prog.bind, ih]
  | setRegs r k ih => simp only [Prog.bind, ih]
  | read a k ih => simp only [Prog.bind, ih]
  | write a v k ih => simp only [Prog.bind, ih]
  | cycle k ih => simp only [Prog.bind, ih]
  | takeNmi k ih => simp only [Prog.bind, ih]
  | quirk q k ih => simp only [Prog.bind, ih]

theorem Prog.bind_eq {α β} (p : Prog α) (f : α → Prog β) : p >>= f = p.bind f := rfl
theorem Prog.pure_eq {α} (a : α) : (pure a : Prog α) = .done a := rfl
theorem Prog.map_eq {α β} (f : α → β) (p : Prog α) : f <$> p = p.bind fun a => .done (f a) := rfl

theorem UInt8.and_255 (x : UInt8) : x &&& 255 = x := by bv_decide

/-- Unfold the status flags and settle a goal about bytes. -/
macro "dep_bits" : tactic =>
  `(tactic| (
    (try simp only [Cpu.znClear, Cpu.zn, PSFlags.carry, PSFlags.zero, PSFlags.interrupt, PSFlags.decimal, PSFlags.brk,
      PSFlags.reserved, PSFlags.overflow, PSFlags.negative, Dep.post, Cpu.pageCrossed, ↓reduceIte, Bool.false_eq_true,
      bne_iff_ne, beq_iff_eq, ne_eq, Bool.cond_eq_ite, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *) <;>
    first | rfl | bv_decide))

/-- Put an instruction's tree in the open where a condition is in the way. -/
macro "dep_open" : tactic =>
  `(tactic| simp only [Prog.bind_eq, Prog.pure_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ite, Prog.bind,
      Functor.discard, Functor.mapConst,
      Cpu.getRegs, Cpu.modRegs, Cpu.busRead, Cpu.busWrite, Cpu.quirk, Cpu.takeNmi,
      Cpu.setA, Cpu.setX, Cpu.setY, Cpu.setSP, Cpu.setPC, Cpu.setPS, Cpu.setFlags, Cpu.clearFlags, Cpu.checkFlag,
      Cpu.dummyRead, Cpu.readByte, Cpu.readWord, Cpu.memoryReadWord, Cpu.push, Cpu.pushWord,
      Cpu.pop, Cpu.popWord, Cpu.readZeroPagePointer, Cpu.indexedAddr, Cpu.fetchOperand, Cpu.getOperandValue,
      Cpu.add, Cpu.cmp, Cpu.shift, Cpu.shiftAddr, Cpu.shiftAcc, Cpu.branchRelative, Cpu.execOp, Cpu.bodyOf, Cpu.irq,
      AddrMode.isMem, ↓reduceIte, Bool.false_eq_true, Bool.or_false, Bool.or_true])

/-- Walk two copies of an instruction's tree side by side. -/
macro "dep_tree" : tactic =>
  `(tactic|
    repeat' (first
      | (apply Sim.getRegs; try dsimp only)
      | (apply Sim.setRegs; try dsimp only)
      | (apply Sim.read; intro _; try dsimp only)
      | (apply Sim.write; try dsimp only)
      | (apply Sim.write' (by dep_bits); try dsimp only)
      | (apply Sim.takeNmi; intro _; try dsimp only)
      | (apply Sim.quirk; try dsimp only)
      | apply Sim.done
      | (apply Sim.ite Iff.rfl <;> intro _)
      | (apply Sim.ite (by dep_bits) <;> intro _)
      | dep_open))

/-- Walk an instruction's tree, checking that it writes nothing. -/
macro "quiet_tree" : tactic =>
  `(tactic|
    repeat' (first
      | (apply Quiet.getRegs; try dsimp only)
      | (apply Quiet.setRegs; try dsimp only)
      | (apply Quiet.read; intro _; try dsimp only)
      | apply Quiet.done
      | (apply Quiet.ite <;> intro _)
      | dep_open))

/-- Prove what the table promises of a program, the table's line being a literal. -/
macro "dep_good_core" : tactic =>
  `(tactic| (
    constructor
    · intro r r' h
      obtain ⟨a, x, y, sp, pc, ps⟩ := r
      obtain ⟨a', x', y', sp', pc', ps'⟩ := r'
      simp only [Dep.agree, Bool.false_eq_true, false_implies, true_and, and_true, forall_const, UInt8.and_zero,
        UInt8.and_255] at h
      repeat (cases ‹_ ∧ _›)
      subst_vars
      dep_tree
      all_goals (
        try simp only [Dep.post, ↓reduceIte, Bool.false_eq_true]
        and_intros
        all_goals dep_bits)
    · intro hp r
      first
        | exact absurd hp (by decide)
        | (obtain ⟨a, x, y, sp, pc, ps⟩ := r
           quiet_tree
           all_goals (constructor <;> first | rfl | bv_decide | (dsimp only; bv_decide)))))


/-- Prove a line of the dependency table. -/
macro "dep_good" : tactic =>
  `(tactic| (
    intro d h
    simp only [Dep.forMode, Dep.forOp, Option.some.injEq] at h
    subst h
    dep_good_core))

theorem Dep.irq_good : Dep.irq.Good Cpu.irq := by
  unfold Dep.irq
  dep_good_core

end NES
