import NES.Proof.Abs
import NES.Proof.DepTable

/-! # The analyser is sound

`Abs.holds A r s` says the machine state `s` is one of those `A` stands for (`r` is the
state the analysis began in, for bytes tagged "as it was"). The theorems here say that
the analyser's answers cover everything the machine can do: `Abs.step_sound` for one
step, `Region.sound` for a checked region, `Region.chain_sound` for regions one after
another. -/

namespace NES

/-! ## Sets of bytes -/

namespace BSet

theorem mem_bytes (v : UInt8) : v ∈ bytes := by
  simp only [bytes, List.mem_map, List.mem_range]
  exact ⟨v.toNat, v.toNat_lt, by simp [Nat.toUInt8]⟩

theorem mem_toList {s : BSet} {v : UInt8} : v ∈ s.toList ↔ s.mem v = true := by
  simp [toList, mem_bytes]

theorem mem_single {v w : UInt8} : (single v).mem w = true ↔ w = v := by
  simp only [single, mem, bit, bne_iff_ne, ne_eq]
  constructor
  · intro h; bv_decide
  · intro h; bv_decide

theorem mem_union {a b : BSet} {v : UInt8} : (a.union b).mem v = (a.mem v || b.mem v) := by
  rw [Bool.eq_iff_iff]
  simp only [union, mem, bit, bne_iff_ne, ne_eq, Bool.or_eq_true]
  constructor
  · intro h; bv_decide
  · intro h; bv_decide

theorem mem_insert {s : BSet} {v w : UInt8} : (s.insert v).mem w = true ↔ s.mem w = true ∨ w = v := by
  simp [insert, mem_union, mem_single]

theorem mem_empty (v : UInt8) : ({} : BSet).mem v = false := by
  rw [Bool.eq_false_iff]
  simp only [mem, bit, bne_iff_ne, ne_eq]
  bv_decide

theorem mem_ofList {l : List UInt8} {v : UInt8} : (ofList l).mem v = true ↔ v ∈ l := by
  suffices h : ∀ (l : List UInt8) (s : BSet), (l.foldl insert s).mem v = true ↔ s.mem v = true ∨ v ∈ l by
    simpa [ofList, mem_empty] using h l {}
  intro l
  induction l with
  | nil => intro s; simp
  | cons w l ih =>
    intro s
    rw [List.foldl_cons, ih, mem_insert]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

theorem subset_mem {a b : BSet} {v : UInt8} (h : a.subset b = true) (hv : a.mem v = true) : b.mem v = true := by
  simp only [subset, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp only [mem, bit, bne_iff_ne, ne_eq] at hv ⊢
  bv_decide

theorem mem_full (v : UInt8) : full.mem v = true := by
  simp only [full, mem, bit, bne_iff_ne, ne_eq]
  bv_decide

end BSet

namespace AV

theorem has_ofSet (v : UInt8) (s : BSet) (x : UInt8) : (ofSet v s).has x = s.mem x := by
  unfold ofSet
  split
  · next h =>
    have h : s = .single v := by simpa using h
    subst h
    simp only [has]
    rw [Bool.eq_iff_iff, beq_iff_eq, BSet.mem_single]
  · rfl

theorem mem_vals {a : AV} {x : UInt8} : x ∈ a.vals ↔ a.has x = true := by
  unfold vals has
  split
  · simp
  · exact BSet.mem_toList

theorem has_any (x : UInt8) : AV.any.has x = true := BSet.mem_full x

theorem has_sub {a b : AV} {x : UInt8} (h : a.sub b = true) (hx : a.has x = true) : b.has x = true := by
  obtain ⟨av, as⟩ := a
  obtain ⟨bv, bs⟩ := b
  cases bs with
  | none =>
    cases as with
    | none =>
      simp only [sub, Option.isNone_none, Bool.true_and, beq_iff_eq] at h
      simp only [has, beq_iff_eq] at hx ⊢
      rw [hx, h]
    | some t => simp [sub] at h
  | some s =>
    cases as with
    | none =>
      simp only [sub] at h
      simp only [has, beq_iff_eq] at hx ⊢
      rw [hx]; exact h
    | some t =>
      simp only [sub] at h
      simp only [has] at hx ⊢
      exact BSet.subset_mem h hx

end AV

/-! ## Programs on the machine without hardware -/

theorem Prog.soft_bind {α β} (rom : ByteArray) (nmi : Bool → Prop) (p : Prog α) (f : α → Prog β) :
    ∀ (s : Soft) (b : β) (s2 : Soft),
      (p.bind f).soft rom nmi s b s2 ↔ ∃ a s1, p.soft rom nmi s a s1 ∧ (f a).soft rom nmi s1 b s2 := by
  induction p with
  | done a =>
    intro s b s2
    constructor
    · intro h; exact ⟨a, s, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', s1, ⟨rfl, rfl⟩, h⟩; exact h
  | getRegs k ih => intro s b s2; exact ih s.regs s b s2
  | setRegs r k ih => intro s b s2; exact ih () { s with regs := r } b s2
  | read addr k ih =>
    intro s b s2
    by_cases hm : Soft.isMem addr = true
    · simp only [Prog.bind, Prog.soft, hm, ↓reduceIte]
      exact ih _ (s.look addr) b s2
    · simp only [Prog.bind, Prog.soft, hm, ↓reduceIte, Bool.false_eq_true]
      constructor
      · rintro ⟨v, h⟩
        obtain ⟨a, s1, h1, h2⟩ := (ih v (s.look addr) b s2).mp h
        exact ⟨a, s1, ⟨v, h1⟩, h2⟩
      · rintro ⟨a, s1, ⟨v, h1⟩, h2⟩
        exact ⟨v, (ih v (s.look addr) b s2).mpr ⟨a, s1, h1, h2⟩⟩
  | write addr v k ih => intro s b s2; exact ih () (s.poke addr v) b s2
  | cycle k ih =>
    intro s b s2
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨a, s1, h1, h2⟩ := (ih c s b s2).mp h
      exact ⟨a, s1, ⟨c, h1⟩, h2⟩
    · rintro ⟨a, s1, ⟨c, h1⟩, h2⟩
      exact ⟨c, (ih c s b s2).mpr ⟨a, s1, h1, h2⟩⟩
  | takeNmi k ih =>
    intro s b s2
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨a, s1, h1, h2⟩ := (ih c s b s2).mp h
      exact ⟨a, s1, ⟨c, hc, h1⟩, h2⟩
    · rintro ⟨a, s1, ⟨c, hc, h1⟩, h2⟩
      exact ⟨c, hc, (ih c s b s2).mpr ⟨a, s1, h1, h2⟩⟩
  | quirk q k ih => intro s b s2; exact ih () s b s2

theorem Soft.poke_regs (s : Soft) (addr : UInt16) (v : UInt8) (r : Regs) :
    ({ s with regs := r } : Soft).poke addr v = { s.poke addr v with regs := r } := by
  unfold Soft.poke
  split
  · rfl
  · split <;> rfl

theorem Soft.poke_regs_eq (s : Soft) (addr : UInt16) (v : UInt8) : (s.poke addr v).regs = s.regs := by
  unfold Soft.poke
  split
  · rfl
  · split <;> rfl

/-- What a program on this machine never changes. -/
theorem Prog.soft_frame {α} (rom : ByteArray) (nmi : Bool → Prop) (p : Prog α) :
    ∀ (s : Soft) (a : α) (s1 : Soft), p.soft rom nmi s a s1 →
      s1.hot = s.hot ∧ s1.age = s.age ∧ s1.nmis = s.nmis ∧ s1.pend = s.pend ∧ s1.irqOk = s.irqOk := by
  have hp : ∀ (s : Soft) addr v, (s.poke addr v).hot = s.hot ∧ (s.poke addr v).age = s.age ∧
      (s.poke addr v).nmis = s.nmis ∧ (s.poke addr v).pend = s.pend ∧ (s.poke addr v).irqOk = s.irqOk := by
    intro s addr v
    unfold Soft.poke
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  induction p with
  | done a => intro s a' s1 h; rw [show s1 = s from h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | getRegs k ih => intro s a s1 h; exact ih s.regs s a s1 h
  | setRegs r k ih => intro s a s1 h; exact ih () { s with regs := r } a s1 h
  | read addr k ih =>
    intro s a s1 h
    by_cases hm : Soft.isMem addr = true
    · simp only [Prog.soft, hm, ↓reduceIte] at h
      exact ih _ (s.look addr) a s1 h
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨v, h⟩ := h; exact ih v (s.look addr) a s1 h
  | write addr v k ih =>
    intro s a s1 h
    have := ih () (s.poke addr v) a s1 h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp s addr v
    rw [h1, h2, h3, h4, h5] at this
    exact this
  | cycle k ih => intro s a s1 h; obtain ⟨c, h⟩ := h; exact ih c s a s1 h
  | takeNmi k ih => intro s a s1 h; obtain ⟨c, _, h⟩ := h; exact ih c s a s1 h
  | quirk q k ih => intro s a s1 h; exact ih () s a s1 h

/-- Two programs that make the same bus accesses run alike on this machine. -/
theorem Sim.soft {α} {Q : Regs → Regs → Prop} (rom : ByteArray) (nmi : Bool → Prop)
    {r : Regs} {p : Prog α} {r' : Regs} {p' : Prog α} (h : Sim Q r p r' p') :
    ∀ (s : Soft) (a : α) (s1 : Soft), s.regs = r → p.soft rom nmi s a s1 →
      ∃ r1', p'.soft rom nmi { s with regs := r' } a { s1 with regs := r1' } ∧ Q s1.regs r1' := by
  induction h with
  | done a hq =>
    intro s a' s1 hr hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨_, ⟨rfl, rfl⟩, hr ▸ hq⟩
  | @getRegs r r' f g _ ih =>
    intro s a s1 hr hs
    have hs : (f s.regs).soft rom nmi s a s1 := hs
    rw [hr] at hs
    exact ih s a s1 hr hs
  | @setRegs r r' r1 r1' f g _ ih =>
    intro s a s1 _ hs
    exact ih { s with regs := r1 } a s1 rfl hs
  | @read r r' addr f g _ ih =>
    intro s a s1 hr hs
    by_cases hm : Soft.isMem addr = true
    · simp only [Prog.soft, hm, ↓reduceIte] at hs ⊢
      exact ih _ (s.look addr) a s1 hr hs
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      obtain ⟨v, hs⟩ := hs
      obtain ⟨r1', h1, h2⟩ := ih v (s.look addr) a s1 hr hs
      exact ⟨r1', ⟨v, h1⟩, h2⟩
  | @write r r' addr v f g _ ih =>
    intro s a s1 hr hs
    have hs : (f ()).soft rom nmi (s.poke addr v) a s1 := hs
    obtain ⟨r1', h1, h2⟩ := ih (s.poke addr v) a s1 (by rw [Soft.poke_regs_eq, hr]) hs
    refine ⟨r1', ?_, h2⟩
    show (g ()).soft rom nmi (({ s with regs := r' } : Soft).poke addr v) a _
    rw [Soft.poke_regs]
    exact h1
  | @takeNmi r r' f g _ ih =>
    intro s a s1 hr hs
    obtain ⟨b, hb, hs⟩ := hs
    obtain ⟨r1', h1, h2⟩ := ih b s a s1 hr hs
    exact ⟨r1', ⟨b, hb, h1⟩, h2⟩
  | @quirk r r' q f g _ ih =>
    intro s a s1 hr hs
    exact ih s a s1 hr hs

/-- A program that writes nothing changes only the registers. -/
theorem Quiet.soft {α} {Q : Regs → Prop} (rom : ByteArray) (nmi : Bool → Prop) {r : Regs} {p : Prog α}
    (h : Quiet Q r p) : ∀ (s : Soft) (a : α) (s1 : Soft), s.regs = r → p.soft rom nmi s a s1 →
      s1 = { s with regs := s1.regs, late := s1.late, polled := s1.polled } ∧
      (s1.late = s.late ∨ s1.late = s.armed) ∧ (s.polled = true → s1.polled = true) ∧ Q s1.regs := by
  induction h with
  | done a hq =>
    intro s a' s1 hr hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨rfl, .inl rfl, id, hr ▸ hq⟩
  | @getRegs r f _ ih =>
    intro s a s1 hr hs
    have hs : (f s.regs).soft rom nmi s a s1 := hs
    rw [hr] at hs
    exact ih s a s1 hr hs
  | @setRegs r r1 f _ ih =>
    intro s a s1 _ hs
    exact ih { s with regs := r1 } a s1 rfl hs
  | @read r addr f _ ih =>
    intro s a s1 hr hs
    by_cases hm : Soft.isMem addr = true
    · simp only [Prog.soft, hm, ↓reduceIte] at hs
      obtain ⟨h1, h2, h3, h4⟩ := ih _ (s.look addr) a s1 hr hs
      exact ⟨h1, .inr (h2.elim id id), fun hp => h3 (by simp [Soft.look, hp]), h4⟩
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at hs
      obtain ⟨v, hs⟩ := hs
      obtain ⟨h1, h2, h3, h4⟩ := ih v (s.look addr) a s1 hr hs
      exact ⟨h1, .inr (h2.elim id id), fun hp => h3 (by simp [Soft.look, hp]), h4⟩

/-! ## What an abstract state stands for -/

theorem Array.get!_set!_self {α} [Inhabited α] (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, h]

theorem Array.get!_set!_ne {α} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h]

/-- What `A` says of byte `i` is true in `s`. -/
def Abs.cellOk (A : Abs) (r s : Soft) (i : Nat) : Prop :=
  if A.tag[i]! == 0 then s.ram[i]! = A.ram[i]!
  else if A.tag[i]! < 3 then (A.tag[i]! == 2 → s.ram[i]! = r.ram[i]!)
  else A.small[i]!.mem s.ram[i]! = true

/-- `s` is one of the states `A` stands for; `r` is the state the analysis began in. -/
structure Abs.holds (A : Abs) (r s : Soft) : Prop where
  pc : s.regs.pc = A.pc
  sp : s.regs.sp = A.sp
  a : A.a.has s.regs.a = true
  x : A.x.has s.regs.x = true
  y : A.y.has s.regs.y = true
  ps : (s.regs.ps ^^^ A.ps) &&& ~~~A.psU = 0
  cells : ∀ i, i < 2048 → A.cellOk r s i
  sizeS : s.ram.size = 2048
  sizeR : A.ram.size = 2048
  sizeT : A.tag.size = 2048
  sizeM : A.small.size = 2048
  nmiOn : s.nmiOn = A.nmiOn
  armed : s.armed = A.armed
  hot : s.hot = A.hot
  age : ∀ n, A.age = some n → s.age = n ∧ n < Soft.gap
  nmis : A.nmisMin ≤ s.nmis
  pend : s.pend = true → A.pend = true
  irq : s.irqOk = false
  late : s.late = true → A.late = true
  polled : A.polled = true → s.polled = true
  dmc : s.dmc = false

/-! ## The writes of one run -/

theorem ramIdx_lt (a : UInt16) : (a &&& 0x07FF).toNat < 2048 := by
  rw [UInt16.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem Log.find_none {l : Log} {i : Nat} : l.find i = none ↔ i ∉ l.cells := by
  induction l with
  | nil => simp [Log.find, Log.cells]
  | cons e t ih =>
    obtain ⟨a, v⟩ := e
    by_cases ha : a < 0x2000
    · by_cases hi : (a &&& 0x07FF).toNat = i
      · simp [Log.find, Log.cells, ha, hi]
      · simp only [Log.find, Log.cells, ha, decide_true, Bool.true_and, beq_iff_eq, hi, ↓reduceIte, ih,
          List.mem_cons, not_or]
        exact ⟨fun h => ⟨fun h' => hi h'.symm, h⟩, fun h => h.2⟩
    · simp [Log.find, Log.cells, ha, ih]

theorem Log.cells_lt {l : Log} {i : Nat} (h : i ∈ l.cells) : i < 2048 := by
  induction l with
  | nil => simp [Log.cells] at h
  | cons e t ih =>
    obtain ⟨a, v⟩ := e
    by_cases ha : a < 0x2000
    · simp only [Log.cells, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ramIdx_lt a
      · exact ih h
    · simp only [Log.cells, ha, ↓reduceIte] at h
      exact ih h

/-- `t` is `s` after the writes in `l`, with registers `r`. -/
structure Mid (s : Soft) (l : Log) (r : Regs) (t : Soft) : Prop where
  regs : t.regs = r
  ram : ∀ i, i < 2048 → t.ram[i]! = (l.find i).getD s.ram[i]!
  size : t.ram.size = 2048
  nmiOn : t.nmiOn = (match l.ctl with | [] => s.nmiOn | v :: _ => v &&& 0x80 != 0)
  armed : t.armed = (s.armed || l.ctl.any (· &&& 0x80 != 0))
  hot : t.hot = s.hot
  age : t.age = s.age
  nmis : t.nmis = s.nmis
  pend : t.pend = s.pend
  irq : t.irqOk = s.irqOk
  late : t.late = Log.late s.armed s.late l
  dmc : t.dmc = (s.dmc || l.dmc)

theorem Mid.start (s : Soft) (h : s.ram.size = 2048) : Mid s [] s.regs s :=
  ⟨rfl, fun _ _ => rfl, h, rfl, by simp [Log.ctl], rfl, rfl, rfl, rfl, rfl, rfl, by simp [Log.dmc]⟩

theorem Mid.setRegs {s : Soft} {l : Log} {r : Regs} {t : Soft} (h : Mid s l r t) (r' : Regs) :
    Mid s l r' { t with regs := r' } :=
  ⟨rfl, h.ram, h.size, h.nmiOn, h.armed, h.hot, h.age, h.nmis, h.pend, h.irq, h.late, h.dmc⟩

theorem Mid.poke {s : Soft} {l : Log} {r : Regs} {t : Soft} (h : Mid s l r t) (addr : UInt16) (v : UInt8) :
    Mid s ((addr, v) :: l) r (t.poke addr v) := by
  unfold Soft.poke
  by_cases ha : addr < 0x2000
  · simp only [ha, ↓reduceIte]
    refine ⟨h.regs, ?_, ?_, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq, h.armed, ?_⟩
    · intro i hi
      show (t.ram.set! (addr &&& 0x07FF).toNat v)[i]! = _
      rw [ByteArray.getElem!_set! _ _ _ _ (by rw [h.size]; exact ramIdx_lt addr)]
      by_cases hi' : (addr &&& 0x07FF).toNat = i
      · simp [Log.find, ha, hi']
      · rw [ite_eq_right hi', h.ram i hi]
        simp only [Log.find, ha, decide_true, Bool.true_and, beq_iff_eq, hi', ↓reduceIte]
    · show (t.ram.set! _ v).size = 2048
      rw [ByteArray.size_set!]; exact h.size
    · simp only [Log.ctl, ha, ↓reduceIte]; exact h.nmiOn
    · simp only [Log.ctl, ha, ↓reduceIte]; exact h.armed
    · have hn : (addr == 0x4015) = false := by bv_decide
      show t.dmc = _
      rw [h.dmc]; simp [Log.dmc, hn]
  · simp only [ha, ↓reduceIte]
    by_cases hc : (addr < 0x4000 && addr &&& 7 == 0) = true
    · simp only [hc, ↓reduceIte]
      refine ⟨h.regs, ?_, h.size, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq, h.armed, ?_⟩
      · intro i hi
        simp only [Log.find, ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact h.ram i hi
      · simp [Log.ctl, ha, hc]
      · simp only [Log.ctl, ha, hc, ↓reduceIte, List.any_cons]
        show (t.armed || v &&& 0x80 != 0) = _
        rw [h.armed]
        cases s.armed <;> cases (v &&& 0x80 != 0) <;> simp
      · have hn : (addr == 0x4015) = false := by bv_decide
        show t.dmc = _
        rw [h.dmc]; simp [Log.dmc, hn]
    · simp only [hc]
      refine ⟨h.regs, ?_, h.size, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq, h.armed, ?_⟩
      · intro i hi
        simp only [Log.find, ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact h.ram i hi
      · simp only [Log.ctl, ha, hc, ↓reduceIte]; exact h.nmiOn
      · simp only [Log.ctl, ha, hc, ↓reduceIte]; exact h.armed
      · show (t.dmc || (addr == 0x4015 && v &&& 0x10 != 0)) = _
        rw [h.dmc]; simp only [Log.dmc]
        cases s.dmc <;> cases l.dmc <;> cases (addr == 0x4015 && v &&& 0x10 != 0) <;> rfl

/-- The bytes a run assumed are what `s` holds. -/
def Agree (s : Soft) (pk : List (Nat × UInt8)) : Prop := ∀ e ∈ pk, s.ram[e.1]! = e.2

theorem Agree.cons {s : Soft} {pk : List (Nat × UInt8)} (h : Agree s pk) {i : Nat} {v : UInt8}
    (hv : s.ram[i]! = v) : Agree s ((i, v) :: pk) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hv
  · exact h e he

theorem Agree.find {s : Soft} {pk : List (Nat × UInt8)} (h : Agree s pk) {i : Nat} {e : Nat × UInt8}
    (he : pk.find? (·.1 == i) = some e) : s.ram[i]! = e.2 := by
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  simp only [beq_iff_eq] at h1
  rw [← h1]; exact h e h2

/-- What the analyser offers for a read covers what the machine reads. -/
theorem Abs.readVals_sound (rom : ByteArray) (A : Abs) {rr s : Soft} (hc : ∀ i, i < 2048 → A.cellOk rr s i)
    {l : Log} {r : Regs} {t : Soft} (hm : Mid s l r t) {pk sn : List (Nat × UInt8)} (hpk : Agree s pk)
    (hsn : Agree s sn) (addr : UInt16) (v : UInt8) (hv : Soft.isMem addr = true → v = t.peek rom addr) :
    match A.readVals rom addr l pk sn with
    | .one w => v = w
    | .many vs => v ∈ vs
    | .same i => s.ram[i]! = v
    | .pick i vs => v ∈ vs ∧ s.ram[i]! = v := by
  unfold Abs.readVals
  by_cases ha : addr < 0x2000
  · have hv : v = t.ram[(addr &&& 0x07FF).toNat]! := by
      rw [hv (by simp [Soft.isMem, ha])]; simp [Soft.peek, ha]
    rw [hm.ram _ (ramIdx_lt addr)] at hv
    have hcell := hc _ (ramIdx_lt addr)
    unfold Abs.cellOk at hcell
    simp only [ha, ↓reduceIte]
    cases hf : l.find (addr &&& 0x07FF).toNat with
    | some w => simp only [hf, Option.getD_some] at hv; exact hv
    | none =>
      simp only [hf, Option.getD_none] at hv
      simp only []
      by_cases h0 : (A.tag[(addr &&& 0x07FF).toNat]! == 0) = true
      · simp only [h0, ↓reduceIte] at hcell ⊢
        rw [hv, hcell]
      · simp only [h0, ↓reduceIte, Bool.false_eq_true] at hcell ⊢
        by_cases h3 : A.tag[(addr &&& 0x07FF).toNat]! < 3
        · simp only [h3, ↓reduceIte]
          cases hs : sn.find? (·.1 == (addr &&& 0x07FF).toNat) with
          | some e => simp only []; rw [hv]; exact hsn.find hs
          | none => simp only []; exact hv.symm
        · simp only [h3, ↓reduceIte] at hcell ⊢
          cases hp : pk.find? (·.1 == (addr &&& 0x07FF).toNat) with
          | some e => simp only []; rw [hv]; exact hpk.find hp
          | none =>
            simp only []
            exact ⟨BSet.mem_toList.mpr (hv ▸ hcell), hv.symm⟩
  · simp only [ha, ↓reduceIte]
    by_cases hb : addr ≥ 0x8000
    · simp only [hb, ↓reduceIte]
      rw [hv (by simp [Soft.isMem, hb])]; simp [Soft.peek, ha]
    · simp only [hb, ↓reduceIte]
      exact BSet.mem_bytes v

/-! ## The analyser's runs cover the machine's -/

theorem foldlM_mono {β} {F : List Out × Nat → β → Option (List Out × Nat)}
    (hF : ∀ st v st', F st v = some st' → ∀ o ∈ st.1, o ∈ st'.1) :
    ∀ (vs : List β) (st st' : List Out × Nat), vs.foldlM F st = some st' → ∀ o ∈ st.1, o ∈ st'.1 := by
  intro vs
  induction vs with
  | nil => intro st st' h o ho; simp only [List.foldlM_nil, pure, Option.some.injEq] at h; exact h ▸ ho
  | cons w ws ih =>
    intro st st' h o ho
    rw [List.foldlM_cons] at h
    cases h1 : F st w with
    | none => rw [h1] at h; exact absurd h (by simp [bind])
    | some st1 =>
      rw [h1] at h
      exact ih st1 st' h o (hF st w st1 h1 o ho)

theorem foldlM_hit {β} {F : List Out × Nat → β → Option (List Out × Nat)}
    (hF : ∀ st v st', F st v = some st' → ∀ o ∈ st.1, o ∈ st'.1) {P : Out → Prop} (v : β)
    (hv : ∀ st st', F st v = some st' → ∃ o ∈ st'.1, P o) :
    ∀ (vs : List β) (st st' : List Out × Nat), v ∈ vs → vs.foldlM F st = some st' → ∃ o ∈ st'.1, P o := by
  intro vs
  induction vs with
  | nil => intro st st' h; simp at h
  | cons w ws ih =>
    intro st st' hmem h
    rw [List.foldlM_cons] at h
    cases h1 : F st w with
    | none => rw [h1] at h; exact absurd h (by simp [bind])
    | some st1 =>
      rw [h1] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · obtain ⟨o, ho, hp⟩ := hv st st1 h1
        exact ⟨o, foldlM_mono hF ws st1 st' h o ho, hp⟩
      · exact ih st1 st' hmem h

theorem Abs.walk_mono {α} (rom : ByteArray) (A : Abs) (nmi : Option Bool) (budget : Nat) (p : Prog α) :
    ∀ (r : Regs) (l : Log) (q : Bool) (pk sn : List (Nat × UInt8)) (st st' : List Out × Nat),
      A.walk rom nmi budget p r l q pk sn st = some st' → ∀ o ∈ st.1, o ∈ st'.1 := by
  induction p with
  | done a =>
    intro r l q pk sn st st' h o ho
    obtain ⟨acc, n⟩ := st
    simp only [Abs.walk] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      rw [← h]; exact List.mem_cons_of_mem _ ho
  | getRegs k ih => intro r l q pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ _ h
  | setRegs r' k ih => intro r l q pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ _ h
  | read addr k ih =>
    intro r l q pk sn st st' h
    simp only [Abs.walk] at h
    split at h
    · exact ih _ _ _ _ _ _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ _ st st' h) _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ _ st st' h) _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ _ st st' h) _ _ _ h
  | write addr v k ih => intro r l q pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ _ h
  | cycle k ih => intro r l q pk sn st st' h; simp [Abs.walk] at h
  | takeNmi k ih =>
    intro r l q pk sn st st' h
    cases nmi with
    | none => simp [Abs.walk] at h
    | some b => simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ _ h
  | quirk q k ih => intro r l q pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ _ h

theorem Soft.poke_mark (s : Soft) : s.poke Log.readMark.1 Log.readMark.2 = s.touch := by
  unfold Soft.poke Log.readMark
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  simp [Soft.touch]

theorem Mid.touch {s : Soft} {l : Log} {r : Regs} {t : Soft} (h : Mid s l r t) (addr : UInt16) :
    Mid s (Log.readMark :: l) r (t.look addr) := by
  have h' := h.poke Log.readMark.1 Log.readMark.2
  rw [Soft.poke_mark] at h'
  exact ⟨h'.regs, h'.ram, h'.size, h'.nmiOn, h'.armed, h'.hot, h'.age, h'.nmis, h'.pend, h'.irq, h'.late, h'.dmc⟩

theorem Soft.poke_polled (s : Soft) (addr : UInt16) (v : UInt8) : (s.poke addr v).polled = s.polled := by
  unfold Soft.poke
  split
  · rfl
  · split <;> rfl

theorem Log.late_mono {a b b' : Bool} {l : Log} (hb : b = true → b' = true) (h : Log.late a b l = true) :
    Log.late a b' l = true := by
  cases l with
  | nil => exact hb h
  | cons _ _ => exact h

/-- Every run of the machine is one of the analyser's runs. -/
theorem Abs.walk_complete {α} (rom : ByteArray) (A : Abs) (nmi : Option Bool) (budget : Nat) {rr s : Soft}
    (hc : ∀ i, i < 2048 → A.cellOk rr s i) (nmiP : Bool → Prop)
    (hn : ∀ b, nmiP b → nmi = none ∨ nmi = some b) (harm : s.armed = A.armed) (p : Prog α) :
    ∀ (t : Soft) (a : α) (s1 : Soft) (r : Regs) (l : Log) (q : Bool) (pk sn : List (Nat × UInt8))
      (st st' : List Out × Nat),
      p.soft rom nmiP t a s1 → Mid s l r t → t.polled = (s.polled || q) → Agree s pk → Agree s sn →
      A.walk rom nmi budget p r l q pk sn st = some st' →
      ∃ o ∈ st'.1, Mid s o.log o.regs s1 ∧ Agree s o.picks ∧ s1.polled = (s.polled || o.polled) := by
  induction p with
  | done a =>
    intro t a' s1 r l q pk sn st st' hs hm hq hpk hsn h
    obtain ⟨acc, n⟩ := st
    obtain ⟨_, rfl⟩ := hs
    simp only [Abs.walk] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact ⟨⟨r, l, pk, q⟩, List.mem_cons_self, hm, hpk, hq⟩
  | getRegs k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    simp only [Abs.walk] at h
    have hs : (k t.regs).soft rom nmiP t a s1 := hs
    rw [hm.regs] at hs
    exact ih r t a s1 r l q pk sn st st' hs hm hq hpk hsn h
  | setRegs r' k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    simp only [Abs.walk] at h
    exact ih () { t with regs := r' } a s1 r' l q pk sn st st' hs (hm.setRegs r') hq hpk hsn h
  | read addr k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    have hq' : (t.look addr).polled = (s.polled || A.poll addr l q) := by
      show (t.polled || (Soft.isStatus addr && !t.armed)) = _
      rw [hq, hm.armed, harm]
      unfold Abs.poll
      cases s.polled <;> cases q <;> rfl
    have hv : ∃ v, (Soft.isMem addr = true → v = t.peek rom addr) ∧ (k v).soft rom nmiP (t.look addr) a s1 := by
      by_cases hmem : Soft.isMem addr = true
      · simp only [Prog.soft, hmem, ↓reduceIte] at hs
        exact ⟨_, fun _ => rfl, hs⟩
      · simp only [Prog.soft, hmem, ↓reduceIte, Bool.false_eq_true] at hs
        obtain ⟨v, hs⟩ := hs
        exact ⟨v, fun h => absurd h hmem, hs⟩
    obtain ⟨v, hv, hs⟩ := hv
    have hrv := A.readVals_sound rom hc hm hpk hsn addr v hv
    simp only [Abs.walk] at h
    split at h
    · next w hw =>
      rw [hw] at hrv
      subst hrv
      exact ih v (t.look addr) a s1 r _ _ pk sn st st' hs (hm.touch addr) hq' hpk hsn h
    · next vs hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st v st' h => A.walk_mono rom nmi budget (k v) _ _ _ _ _ st st' h) v
        (fun st st' h => ih v (t.look addr) a s1 r _ _ pk sn st st' hs (hm.touch addr) hq' hpk hsn h) vs st st' hrv h
    · next i hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st w st' h => A.walk_mono rom nmi budget (k w) r _ _ pk ((i, w) :: sn) st st' h) v
        (fun st st' h => ih v (t.look addr) a s1 r _ _ pk _ st st' hs (hm.touch addr) hq' hpk (hsn.cons hrv) h) _ st st' (BSet.mem_bytes v) h
    · next i vs hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st w st' h => A.walk_mono rom nmi budget (k w) r _ _ ((i, w) :: pk) sn st st' h) v
        (fun st st' h => ih v (t.look addr) a s1 r _ _ _ sn st st' hs (hm.touch addr) hq' (hpk.cons hrv.2) hsn h) vs st st' hrv.1 h
  | write addr v k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    simp only [Abs.walk] at h
    exact ih () (t.poke addr v) a s1 r _ q pk sn st st' hs (hm.poke addr v) (by rw [Soft.poke_polled]; exact hq) hpk hsn h
  | cycle k ih => intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h; simp [Abs.walk] at h
  | takeNmi k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    obtain ⟨b, hb, hs⟩ := hs
    rcases hn b hb with hnb | hnb
    · subst hnb; simp [Abs.walk] at h
    · subst hnb
      simp only [Abs.walk] at h
      exact ih b t a s1 r l q pk sn st st' hs hm hq hpk hsn h
  | quirk q k ih =>
    intro t a s1 r l q pk sn st st' hs hm hq hpk hsn h
    simp only [Abs.walk] at h
    exact ih () t a s1 r l q pk sn st st' hs hm hq hpk hsn h

/-! ## The state after a group of runs -/

/-- The arrays have the right sizes. -/
def Abs.wf (A : Abs) : Prop := A.ram.size = 2048 ∧ A.tag.size = 2048 ∧ A.small.size = 2048

/-- `B` is `A` except for what it says of RAM. -/
def Abs.sameBut (A B : Abs) : Prop :=
  B.a = A.a ∧ B.x = A.x ∧ B.y = A.y ∧ B.sp = A.sp ∧ B.pc = A.pc ∧ B.ps = A.ps ∧ B.psU = A.psU ∧
  B.nmiOn = A.nmiOn ∧ B.armed = A.armed ∧ B.hot = A.hot ∧ B.age = A.age ∧ B.nmisMin = A.nmisMin ∧ B.pend = A.pend ∧
  B.late = A.late ∧ B.polled = A.polled

theorem Abs.sameBut.refl (A : Abs) : A.sameBut A :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Abs.sameBut.trans {A B C : Abs} (h1 : A.sameBut B) (h2 : B.sameBut C) : A.sameBut C := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15⟩

theorem Abs.setKnown_sameBut (A : Abs) (i : Nat) (v : UInt8) : A.sameBut (A.setKnown i v) := Abs.sameBut.refl A

theorem Abs.setKnown_wf {A : Abs} (h : A.wf) (i : Nat) (v : UInt8) : (A.setKnown i v).wf :=
  ⟨by show (A.ram.set! i v).size = 2048; rw [ByteArray.size_set!]; exact h.1,
   by show (A.tag.set! i 0).size = 2048; rw [ByteArray.size_set!]; exact h.2.1, h.2.2⟩

theorem Abs.setCell_sameBut (A : Abs) (i : Nat) (v : UInt8) (S : BSet) : A.sameBut (A.setCell i v S) := by
  unfold Abs.setCell
  split
  · exact Abs.sameBut.refl A
  · split <;> exact Abs.sameBut.refl A

theorem Abs.setCell_wf {A : Abs} (h : A.wf) (i : Nat) (v : UInt8) (S : BSet) : (A.setCell i v S).wf := by
  unfold Abs.setCell
  split
  · exact Abs.setKnown_wf h i v
  · split
    · exact ⟨h.1, by show (A.tag.set! i 1).size = 2048; rw [ByteArray.size_set!]; exact h.2.1, h.2.2⟩
    · exact ⟨h.1, by show (A.tag.set! i 3).size = 2048; rw [ByteArray.size_set!]; exact h.2.1,
        by show (A.small.set! i S).size = 2048; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.2.2⟩

theorem Abs.cellOk_setKnown_self {A : Abs} (hw : A.wf) {i : Nat} (hi : i < 2048) (v : UInt8) (rr s : Soft) :
    (A.setKnown i v).cellOk rr s i ↔ s.ram[i]! = v := by
  unfold Abs.cellOk Abs.setKnown
  simp only []
  rw [ByteArray.getElem!_set!_self _ _ _ (by rw [hw.2.1]; exact hi),
    ByteArray.getElem!_set!_self _ _ _ (by rw [hw.1]; exact hi)]
  simp

theorem Abs.cellOk_setKnown_ne (A : Abs) {i j : Nat} (h : i ≠ j) (v : UInt8) (rr s : Soft) :
    (A.setKnown i v).cellOk rr s j ↔ A.cellOk rr s j := by
  unfold Abs.cellOk Abs.setKnown
  simp only []
  rw [ByteArray.getElem!_set!_ne _ _ _ _ h, ByteArray.getElem!_set!_ne _ _ _ _ h]

theorem Abs.cellOk_setCell_self {A : Abs} (hw : A.wf) {i : Nat} (hi : i < 2048) (v : UInt8) (S : BSet) (rr s : Soft)
    (hv : S.mem s.ram[i]! = true) : (A.setCell i v S).cellOk rr s i := by
  unfold Abs.setCell
  split
  · next h =>
    have h : S = .single v := by simpa using h
    rw [Abs.cellOk_setKnown_self hw hi]
    rw [h] at hv
    exact BSet.mem_single.mp hv
  · split
    · unfold Abs.cellOk
      simp only []
      rw [ByteArray.getElem!_set!_self _ _ _ (by rw [hw.2.1]; exact hi)]
      simp
    · unfold Abs.cellOk
      simp only []
      rw [ByteArray.getElem!_set!_self _ _ _ (by rw [hw.2.1]; exact hi),
        Array.get!_set!_self _ _ _ (by rw [hw.2.2]; exact hi)]
      simpa using hv

theorem Abs.cellOk_setCell_ne (A : Abs) {i j : Nat} (h : i ≠ j) (v : UInt8) (S : BSet) (rr s : Soft) :
    (A.setCell i v S).cellOk rr s j ↔ A.cellOk rr s j := by
  unfold Abs.setCell
  split
  · exact Abs.cellOk_setKnown_ne A h v rr s
  · split
    · unfold Abs.cellOk
      simp only []
      rw [ByteArray.getElem!_set!_ne _ _ _ _ h]
    · unfold Abs.cellOk
      simp only []
      rw [ByteArray.getElem!_set!_ne _ _ _ _ h, Array.get!_set!_ne _ _ _ _ h]

/-- What `A` says of a byte depends only on what the byte holds. -/
theorem Abs.cellOk_congr (A : Abs) (rr : Soft) {s s' : Soft} {i : Nat} (h : s'.ram[i]! = s.ram[i]!) :
    A.cellOk rr s' i ↔ A.cellOk rr s i := by
  unfold Abs.cellOk
  rw [h]

theorem Abs.foldl_setKnown {rr s : Soft} (pk : List (Nat × UInt8)) (hpk : Agree s pk) :
    ∀ (A : Abs), A.wf → (pk.foldl (fun A p => A.setKnown p.1 p.2) A).wf ∧
      A.sameBut (pk.foldl (fun A p => A.setKnown p.1 p.2) A) ∧
      ∀ j, j < 2048 → A.cellOk rr s j → (pk.foldl (fun A p => A.setKnown p.1 p.2) A).cellOk rr s j := by
  induction pk with
  | nil => intro A hw; exact ⟨hw, Abs.sameBut.refl A, fun _ _ h => h⟩
  | cons e pk ih =>
    intro A hw
    have hpk' : Agree s pk := fun e' he' => hpk e' (List.mem_cons_of_mem _ he')
    obtain ⟨h1, h2, h3⟩ := ih hpk' (A.setKnown e.1 e.2) (Abs.setKnown_wf hw _ _)
    refine ⟨h1, (Abs.setKnown_sameBut A e.1 e.2).trans h2, ?_⟩
    intro j hj hc
    apply h3 j hj
    by_cases hij : e.1 = j
    · subst hij
      rw [Abs.cellOk_setKnown_self hw hj]
      exact hpk e List.mem_cons_self
    · rw [Abs.cellOk_setKnown_ne A hij]; exact hc

theorem Abs.foldl_setCell {rr s : Soft} (val : Nat → UInt8) (S : Nat → BSet) (cells : List Nat)
    (hin : ∀ i ∈ cells, i < 2048 ∧ (S i).mem s.ram[i]! = true) :
    ∀ (A : Abs), A.wf → (∀ j, j < 2048 → j ∉ cells → A.cellOk rr s j) →
      (cells.foldl (fun A i => A.setCell i (val i) (S i)) A).wf ∧
      A.sameBut (cells.foldl (fun A i => A.setCell i (val i) (S i)) A) ∧
      ∀ j, j < 2048 → (cells.foldl (fun A i => A.setCell i (val i) (S i)) A).cellOk rr s j := by
  induction cells with
  | nil => intro A hw h; exact ⟨hw, Abs.sameBut.refl A, fun j hj => h j hj (by simp)⟩
  | cons i cells ih =>
    intro A hw h
    have hin' : ∀ i' ∈ cells, i' < 2048 ∧ (S i').mem s.ram[i']! = true :=
      fun i' hi' => hin i' (List.mem_cons_of_mem _ hi')
    obtain ⟨hi, hv⟩ := hin i List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := ih hin' (A.setCell i (val i) (S i)) (Abs.setCell_wf hw _ _ _) (by
      intro j hj hn
      by_cases hij : i = j
      · subst hij; exact Abs.cellOk_setCell_self hw hi _ _ _ _ hv
      · rw [Abs.cellOk_setCell_ne A hij]
        exact h j hj (by simp only [List.mem_cons, not_or]; exact ⟨fun e => hij e.symm, hn⟩))
    exact ⟨h1, (Abs.setCell_sameBut A i _ _).trans h2, h3⟩

theorem foldl_or_ge {β} (f : β → UInt8) (l : List β) :
    ∀ (acc : UInt8), acc &&& ~~~(l.foldl (fun acc g => acc ||| f g) acc) = 0 ∧
      ∀ g ∈ l, f g &&& ~~~(l.foldl (fun acc g => acc ||| f g) acc) = 0 := by
  induction l with
  | nil => intro acc; exact ⟨by simp only [List.foldl_nil]; bv_decide, fun g hg => by simp at hg⟩
  | cons w l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (acc ||| f w)
    simp only [List.foldl_cons]
    refine ⟨by bv_decide, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · bv_decide
    · exact h2 g hg

theorem groupOuts_mem (d : Dep) {outs : List Out} {o : Out} (h : o ∈ outs) :
    ∃ G ∈ groupOuts d outs, o ∈ G ∧ ∀ g ∈ G, Out.key d g = Out.key d o := by
  refine ⟨outs.filter fun g => Out.key d g == Out.key d o, ?_, ?_, ?_⟩
  · unfold groupOuts
    exact List.mem_map.mpr ⟨Out.key d o, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨o, h, rfl⟩), rfl⟩
  · exact List.mem_filter.mpr ⟨h, by simp⟩
  · intro g hg
    have := (List.mem_filter.mp hg).2
    simpa using this

/-- What `Abs.after` returns holds of the machine after the run that `o` stands for. -/
theorem Abs.after_sound {A : Abs} {d : Dep} {G : List Out} {B : Abs} (h : A.after d G = some B)
    {rr s s1 : Soft} {r r' : Regs} {o : Out}
    (hw : A.wf) (hcells : ∀ i, i < 2048 → A.cellOk rr s i)
    (ha : A.a.has r.a = true) (hx : A.x.has r.x = true) (hy : A.y.has r.y = true)
    (hps : (r.ps ^^^ A.ps) &&& ~~~A.psU = 0)
    (hagree : d.agree r r') (hpost : d.post r r' s1.regs o.regs)
    (hoG : o ∈ G) (hkey : ∀ g ∈ G, Out.key d g = Out.key d o)
    (hpk : Agree s o.picks)
    (hram : ∀ i, i < 2048 → s1.ram[i]! = (o.log.find i).getD s.ram[i]!)
    (hnmiOn : s1.nmiOn = (match o.log.ctl with | [] => A.nmiOn | v :: _ => v &&& 0x80 != 0))
    (harmed : s1.armed = (A.armed || o.log.ctl.any (· &&& 0x80 != 0)))
    (hlate : s1.late = true → o.log.late A.armed (A.armed || A.late) = true)
    (hpoll : A.polled = true ∨ o.polled = true → s1.polled = true) :
    B.wf ∧ s1.regs.pc = B.pc ∧ s1.regs.sp = B.sp ∧ B.a.has s1.regs.a = true ∧ B.x.has s1.regs.x = true ∧
    B.y.has s1.regs.y = true ∧ (s1.regs.ps ^^^ B.ps) &&& ~~~B.psU = 0 ∧ (∀ i, i < 2048 → B.cellOk rr s1 i) ∧
    s1.nmiOn = B.nmiOn ∧ s1.armed = B.armed ∧ B.hot = A.hot ∧ B.age = A.age ∧ B.nmisMin = A.nmisMin ∧
    B.pend = A.pend ∧ (s1.late = true → B.late = true) ∧ (B.polled = true → s1.polled = true) ∧
    o.log.dmc = false := by
  unfold Abs.after at h
  cases G with
  | nil => simp at h
  | cons h0 rest =>
    simp only [] at h
    split at h
    · next hall =>
      simp only [Option.some.injEq] at h
      have ho := List.all_eq_true.mp hall o hoG
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
      obtain ⟨⟨⟨⟨hosp, hopc⟩, hocells⟩, hoctl⟩, hodmc⟩ := ho
      have hk0 := hkey h0 List.mem_cons_self
      simp only [Out.key, Prod.mk.injEq] at hk0
      obtain ⟨_, hk0ps, hk0pk⟩ := hk0
      obtain ⟨hp1, hp2, hpa, hpx, hpy, hpw, hpf, hpf'⟩ := hpost
      obtain ⟨hg1, hg2, hga, hgx, hgy, hgps⟩ := hagree
      -- the bytes the run assumed
      have hA1w : (A.afterRegs d h0 (h0 :: rest)).wf := hw
      obtain ⟨hw2, hs2, hc2⟩ := Abs.foldl_setKnown (rr := rr) (s := s) h0.picks (hk0pk ▸ hpk)
        (A.afterRegs d h0 (h0 :: rest)) hA1w
      -- the bytes the run wrote
      obtain ⟨hw3, hs3, hc3⟩ := Abs.foldl_setCell (rr := rr) (s := s1) (fun i => (h0.log.find i).getD 0)
        (fun i => BSet.ofList ((h0 :: rest).map fun g => (g.log.find i).getD 0)) h0.log.cells (by
          intro i hi
          refine ⟨Log.cells_lt hi, ?_⟩
          rw [hram i (Log.cells_lt hi)]
          have hne : o.log.find i ≠ none := fun hn => (Log.find_none.mp hn) (hocells ▸ hi)
          obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.mp hne
          rw [hw', Option.getD_some]
          exact BSet.mem_ofList.mpr (List.mem_map.mpr ⟨o, hoG, by rw [hw', Option.getD_some]⟩))
        _ hw2 (by
          intro j hj hn
          have hnone : o.log.find j = none := Log.find_none.mpr (hocells ▸ hn)
          have hsame : s1.ram[j]! = s.ram[j]! := by rw [hram j hj, hnone, Option.getD_none]
          rw [Abs.cellOk_congr _ rr hsame]
          exact hc2 j hj (hcells j hj))
      rw [h] at hw3 hs3 hc3
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hs2.trans hs3
      refine ⟨hw3, ?_, ?_, ?_, ?_, ?_, ?_, hc3, ?_, ?_, e10, e11, e12, e13, ?_, ?_, hodmc⟩
      · rw [e5]; show s1.regs.pc = h0.regs.pc; rw [← hopc, hp1]
      · rw [e4]; show s1.regs.sp = h0.regs.sp; rw [← hosp, hp2]
      · rw [e1]
        show (if (d.ra || d.wa) = true then AV.ofSet h0.regs.a (BSet.ofList ((h0 :: rest).map (·.regs.a))) else A.a).has
          s1.regs.a = true
        by_cases hd : (d.ra || d.wa) = true
        · rw [ite_eq_left hd, AV.has_ofSet, BSet.mem_ofList]
          refine List.mem_map.mpr ⟨o, hoG, ?_⟩
          by_cases hwa : d.wa = true
          · rw [ite_eq_left hwa] at hpa; exact hpa
          · rw [ite_eq_right hwa] at hpa
            have hra : d.ra = true := by simpa [hwa] using hd
            show o.regs.a = s1.regs.a
            rw [hpa.2, hpa.1, hga hra]
        · rw [ite_eq_right hd]
          have hwa : ¬d.wa = true := fun hh => hd (by simp [hh])
          rw [ite_eq_right hwa] at hpa
          rw [hpa.1]; exact ha
      · rw [e2]
        show (if (d.rx || d.wx) = true then AV.ofSet h0.regs.x (BSet.ofList ((h0 :: rest).map (·.regs.x))) else A.x).has
          s1.regs.x = true
        by_cases hd : (d.rx || d.wx) = true
        · rw [ite_eq_left hd, AV.has_ofSet, BSet.mem_ofList]
          refine List.mem_map.mpr ⟨o, hoG, ?_⟩
          by_cases hwa : d.wx = true
          · rw [ite_eq_left hwa] at hpx; exact hpx
          · rw [ite_eq_right hwa] at hpx
            have hra : d.rx = true := by simpa [hwa] using hd
            show o.regs.x = s1.regs.x
            rw [hpx.2, hpx.1, hgx hra]
        · rw [ite_eq_right hd]
          have hwa : ¬d.wx = true := fun hh => hd (by simp [hh])
          rw [ite_eq_right hwa] at hpx
          rw [hpx.1]; exact hx
      · rw [e3]
        show (if (d.ry || d.wy) = true then AV.ofSet h0.regs.y (BSet.ofList ((h0 :: rest).map (·.regs.y))) else A.y).has
          s1.regs.y = true
        by_cases hd : (d.ry || d.wy) = true
        · rw [ite_eq_left hd, AV.has_ofSet, BSet.mem_ofList]
          refine List.mem_map.mpr ⟨o, hoG, ?_⟩
          by_cases hwa : d.wy = true
          · rw [ite_eq_left hwa] at hpy; exact hpy
          · rw [ite_eq_right hwa] at hpy
            have hra : d.ry = true := by simpa [hwa] using hd
            show o.regs.y = s1.regs.y
            rw [hpy.2, hpy.1, hgy hra]
        · rw [ite_eq_right hd]
          have hwa : ¬d.wy = true := fun hh => hd (by simp [hh])
          rw [ite_eq_right hwa] at hpy
          rw [hpy.1]; exact hy
      · rw [e6, e7]
        have hdiff := (foldl_or_ge (fun g : Out => (g.regs.ps ^^^ h0.regs.ps) &&& (d.rps ||| d.wps)) (h0 :: rest) 0).2 o hoG
        show (s1.regs.ps ^^^ ((A.ps &&& ~~~(d.rps ||| d.wps)) ||| (h0.regs.ps &&& (d.rps ||| d.wps)))) &&&
          ~~~((A.psU &&& ~~~(d.rps ||| d.wps)) |||
            (h0 :: rest).foldl (fun acc g => acc ||| ((g.regs.ps ^^^ h0.regs.ps) &&& (d.rps ||| d.wps))) 0) = 0
        generalize (h0 :: rest).foldl (fun acc g => acc ||| ((g.regs.ps ^^^ h0.regs.ps) &&& (d.rps ||| d.wps))) 0 = diff
          at hdiff ⊢
        bv_decide
      · rw [e8, hnmiOn, hoctl]; rfl
      · rw [e9, harmed, hoctl]; rfl
      · intro hl
        rw [e14]
        exact List.any_eq_true.mpr ⟨o, hoG, hlate hl⟩
      · intro hb
        rw [e15] at hb
        have hb : (A.polled || (h0 :: rest).all (·.polled)) = true := hb
        rcases Bool.or_eq_true_iff.mp hb with hb | hb
        · exact hpoll (.inl hb)
        · exact hpoll (.inr (List.all_eq_true.mp hb o hoG))
    · exact absurd h (by simp)

/-! ## One step -/

theorem Abs.variants_mem (A : Abs) (d : Dep) (pc : UInt16) (r : Regs) (hpc : r.pc = pc) (hsp : r.sp = A.sp)
    (ha : A.a.has r.a = true) (hx : A.x.has r.x = true) (hy : A.y.has r.y = true)
    (hps : (r.ps ^^^ A.ps) &&& ~~~A.psU = 0) : ∃ r' ∈ A.variants d pc, d.agree r r' := by
  refine ⟨{ a := if d.ra then r.a else A.a.v, x := if d.rx then r.x else A.x.v, y := if d.ry then r.y else A.y.v,
            sp := A.sp, pc := pc,
            ps := if A.psU &&& d.rps == 0 then A.ps else (A.ps &&& ~~~(A.psU &&& d.rps)) ||| (r.ps &&& (A.psU &&& d.rps)) },
    ?_, ?_⟩
  · unfold Abs.variants
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨_, ?_, _, ?_, _, ?_, _, ?_, rfl⟩
    · cases d.ra <;> simp [AV.mem_vals, ha]
    · cases d.rx <;> simp [AV.mem_vals, hx]
    · cases d.ry <;> simp [AV.mem_vals, hy]
    · by_cases hm : (A.psU &&& d.rps == 0) = true
      · simp [hm]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_filter, beq_iff_eq]
        exact ⟨BSet.mem_bytes _, by bv_decide⟩
  · refine ⟨hpc.symm, hsp.symm, ?_, ?_, ?_, ?_⟩
    · intro h; simp [h]
    · intro h; simp [h]
    · intro h; simp [h]
    · show (if A.psU &&& d.rps == 0 then A.ps else _) &&& d.rps = r.ps &&& d.rps
      by_cases hm : (A.psU &&& d.rps == 0) = true
      · rw [ite_eq_left hm]
        have hm' : A.psU &&& d.rps = 0 := by simpa using hm
        bv_decide
      · rw [ite_eq_right hm]
        bv_decide

theorem mapM_some_mem {α β} {f : α → Option β} : ∀ {l : List α} {L : List β}, l.mapM f = some L →
    ∀ a ∈ l, ∃ b ∈ L, f a = some b := by
  intro l
  induction l with
  | nil => intro L _ a ha; simp at ha
  | cons w l ih =>
    intro L h a ha
    rw [List.mapM_cons] at h
    cases hw : f w with
    | none => rw [hw] at h; simp [bind] at h
    | some b =>
      rw [hw] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp [bind] at h
      | some bs =>
        rw [hl] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, List.mem_cons_self, hw⟩
        · obtain ⟨b', hb', hf⟩ := ih hl a ha
          exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩

/-- A program run from a state `A` knows the registers and RAM of ends in a state one of
the grouped results knows. -/
theorem Abs.grouped_sound (rom : ByteArray) {A : Abs} {d : Dep} {nmi : Option Bool} {p : Prog Unit} {pc : UInt16}
    {outs : List Out} {L : List Abs} (hruns : A.runs rom d nmi p pc = some outs) (hL : A.grouped d outs = some L)
    (hsim : ∀ r r', d.agree r r' → Sim (d.post r r') r p r' p)
    {rr t s1 : Soft} (nmiP : Bool → Prop) (hn : ∀ b, nmiP b → nmi = none ∨ nmi = some b)
    (hw : A.wf) (hc : ∀ i, i < 2048 → A.cellOk rr t i) (hsz : t.ram.size = 2048)
    (hpc : t.regs.pc = pc) (hsp : t.regs.sp = A.sp)
    (ha : A.a.has t.regs.a = true) (hx : A.x.has t.regs.x = true) (hy : A.y.has t.regs.y = true)
    (hps : (t.regs.ps ^^^ A.ps) &&& ~~~A.psU = 0) (hnmiOn : t.nmiOn = A.nmiOn) (harmed : t.armed = A.armed)
    (hlate : t.late = true → (A.armed || A.late) = true) (hpoll : A.polled = true → t.polled = true)
    (hs : p.soft rom nmiP t () s1) :
    ∃ B ∈ L, B.wf ∧ s1.regs.pc = B.pc ∧ s1.regs.sp = B.sp ∧ B.a.has s1.regs.a = true ∧ B.x.has s1.regs.x = true ∧
      B.y.has s1.regs.y = true ∧ (s1.regs.ps ^^^ B.ps) &&& ~~~B.psU = 0 ∧ (∀ i, i < 2048 → B.cellOk rr s1 i) ∧
      s1.nmiOn = B.nmiOn ∧ s1.armed = B.armed ∧ B.hot = A.hot ∧ B.age = A.age ∧ B.nmisMin = A.nmisMin ∧
      B.pend = A.pend ∧ s1.ram.size = 2048 ∧ s1.hot = t.hot ∧ s1.age = t.age ∧ s1.nmis = t.nmis ∧
      s1.pend = t.pend ∧ s1.irqOk = t.irqOk ∧ (s1.late = true → B.late = true) ∧
      (B.polled = true → s1.polled = true) ∧ s1.dmc = t.dmc := by
  obtain ⟨r', hr', hagree⟩ := A.variants_mem d pc t.regs hpc hsp ha hx hy hps
  obtain ⟨r1', hs', hpost⟩ := (hsim t.regs r' hagree).soft rom nmiP t () s1 rfl hs
  unfold Abs.runs at hruns
  obtain ⟨st', hfold, rfl⟩ := Option.map_eq_some_iff.mp hruns
  obtain ⟨o, ho, hmid, hpk, hop⟩ := foldlM_hit
    (F := fun st r => A.walk rom nmi (if d.pure then Abs.pureBudget else Abs.budget) p r [] false [] [] st)
    (P := fun o => Mid { t with regs := r' } o.log o.regs { s1 with regs := r1' } ∧ Agree { t with regs := r' } o.picks ∧
      s1.polled = (t.polled || o.polled))
    (fun st r st' h => A.walk_mono rom nmi _ p r [] false [] [] st st' h) r'
    (fun st st' h => A.walk_complete rom nmi _ (rr := rr) (s := { t with regs := r' }) hc nmiP hn harmed p
      { t with regs := r' } () { s1 with regs := r1' } r' [] false [] [] st st' hs' (Mid.start _ hsz)
      (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) h)
    _ _ _ hr' hfold
  obtain ⟨G, hG, hoG, hkey⟩ := groupOuts_mem d ho
  obtain ⟨B, hB, hafter⟩ := mapM_some_mem hL G hG
  have hreg : o.regs = r1' := hmid.regs.symm
  have h := Abs.after_sound (rr := rr) (s := t) (s1 := s1) (r := t.regs) (r' := r') (o := o) hafter hw hc ha hx hy hps
    hagree (hreg ▸ hpost) hoG hkey hpk hmid.ram (by rw [← hnmiOn]; exact hmid.nmiOn) (by rw [← harmed]; exact hmid.armed)
    (by
      intro hl
      have hml : s1.late = Log.late t.armed t.late o.log := hmid.late
      rw [hml, harmed] at hl
      exact Log.late_mono hlate hl)
    (by
      intro hp
      rw [hop]
      rcases hp with hp | hp
      · rw [hpoll hp]; rfl
      · rw [hp]; simp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  have hd : s1.dmc = t.dmc := by
    have := hmid.dmc
    rw [h17] at this
    simpa using this
  exact ⟨B, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hmid.size, hmid.hot, hmid.age,
    hmid.nmis, hmid.pend, hmid.irq, h15, h16, hd⟩

/-- The pieces `Abs.grouped_sound` gives, put together. -/
theorem Abs.holds_of_parts {A B : Abs} {rr t s1 : Soft} (hhot : t.hot = A.hot)
    (hage : ∀ n, A.age = some n → t.age = n ∧ n < Soft.gap) (hnmis : A.nmisMin ≤ t.nmis)
    (hpend : t.pend = true → A.pend = true) (hirq : t.irqOk = false) (hdmc : t.dmc = false)
    (h : B.wf ∧ s1.regs.pc = B.pc ∧ s1.regs.sp = B.sp ∧ B.a.has s1.regs.a = true ∧ B.x.has s1.regs.x = true ∧
      B.y.has s1.regs.y = true ∧ (s1.regs.ps ^^^ B.ps) &&& ~~~B.psU = 0 ∧ (∀ i, i < 2048 → B.cellOk rr s1 i) ∧
      s1.nmiOn = B.nmiOn ∧ s1.armed = B.armed ∧ B.hot = A.hot ∧ B.age = A.age ∧ B.nmisMin = A.nmisMin ∧
      B.pend = A.pend ∧ s1.ram.size = 2048 ∧ s1.hot = t.hot ∧ s1.age = t.age ∧ s1.nmis = t.nmis ∧
      s1.pend = t.pend ∧ s1.irqOk = t.irqOk ∧ (s1.late = true → B.late = true) ∧
      (B.polled = true → s1.polled = true) ∧ s1.dmc = t.dmc) : B.holds rr s1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  exact {
    pc := h2, sp := h3, a := h4, x := h5, y := h6, ps := h7, cells := h8, sizeS := h15
    sizeR := h1.1, sizeT := h1.2.1, sizeM := h1.2.2, nmiOn := h9, armed := h10
    hot := by rw [h16, h11, hhot]
    age := fun n hn => by rw [h17]; exact hage n (h12 ▸ hn)
    nmis := by rw [h13, h18]; exact hnmis
    pend := fun hp => by rw [h14]; exact hpend (h19 ▸ hp)
    irq := by rw [h20]; exact hirq
    late := h21
    polled := h22
    dmc := by rw [h23]; exact hdmc }

theorem Abs.holds.wf {A : Abs} {rr s : Soft} (h : A.holds rr s) : A.wf := ⟨h.sizeR, h.sizeT, h.sizeM⟩

theorem Cpu.getOpCode_soft (rom : ByteArray) (nmiP : Bool → Prop) (s : Soft) (a : UInt8) (s' : Soft)
    (hpc : s.regs.pc ≥ 0x8000) (h : Cpu.getOpCode.soft rom nmiP s a s') :
    a = rom[(s.regs.pc.toNat - 0x8000) % rom.size]! ∧
      s' = { s with regs := { s.regs with pc := s.regs.pc + 1 }, late := s.armed } := by
  have hlt : ¬s.regs.pc < 0x2000 := by bv_decide
  have hmem : Soft.isMem s.regs.pc = true := by simp [Soft.isMem, hpc]
  have hst : Soft.isStatus s.regs.pc = false := by
    simp only [Soft.isStatus, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (.inr (by bv_decide))
  have hlook : s.look s.regs.pc = { s with late := s.armed } := by
    unfold Soft.look; rw [hst]; simp
  have h' : (if Soft.isMem s.regs.pc = true then
      (a = s.peek rom s.regs.pc ∧ s' = { s.look s.regs.pc with regs := { s.regs with pc := s.regs.pc + 1 } })
      else ∃ v, (a = v ∧ s' = { s.look s.regs.pc with regs := { s.regs with pc := s.regs.pc + 1 } })) := h
  rw [ite_eq_left hmem, hlook] at h'
  refine ⟨?_, h'.2⟩
  rw [h'.1]
  simp [Soft.peek, hlt]

theorem Soft.quiet_fields {s' s1 : Soft}
    (hq : s1 = { s' with regs := s1.regs, late := s1.late, polled := s1.polled }) :
    s1.ram = s'.ram ∧ s1.nmiOn = s'.nmiOn ∧ s1.armed = s'.armed ∧ s1.hot = s'.hot ∧ s1.age = s'.age ∧
    s1.nmis = s'.nmis ∧ s1.pend = s'.pend ∧ s1.irqOk = s'.irqOk ∧ s1.dmc = s'.dmc :=
  ⟨(congrArg Soft.ram hq :), (congrArg Soft.nmiOn hq :), (congrArg Soft.armed hq :), (congrArg Soft.hot hq :),
   (congrArg Soft.age hq :), (congrArg Soft.nmis hq :), (congrArg Soft.pend hq :), (congrArg Soft.irqOk hq :),
   (congrArg Soft.dmc hq :)⟩

theorem Dep.agree_refl (d : Dep) (r : Regs) : d.agree r r := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

set_option maxRecDepth 8000 in
/-- The instruction at `A`'s program counter, the clock aside. -/
theorem Abs.instrSuccs_sound {rom : ByteArray} {A : Abs} {L : List Abs} {rr s s1 : Soft}
    (hL : A.instrSuccs rom rom[(A.pc.toNat - 0x8000) % rom.size]! = some L) (hA : A.holds rr s)
    (hpc : A.pc ≥ 0x8000) (hs : Cpu.instr.soft rom (fun _ => True) s () s1) : ∃ B ∈ L, B.holds rr s1 := by
  have hs : (Cpu.getOpCode.bind Cpu.body).soft rom (fun _ => True) s () s1 := hs
  obtain ⟨op, s', h1, h2⟩ := (Prog.soft_bind rom _ Cpu.getOpCode Cpu.body s () s1).mp hs
  obtain ⟨hop, hs'⟩ := Cpu.getOpCode_soft rom _ s op s' (by rw [hA.pc]; exact hpc) h1
  rw [hA.pc] at hop
  subst hop
  subst hs'
  unfold Abs.instrSuccs at hL
  split at hL
  · exact absurd hL (by simp)
  · next d hd =>
    have good := depOf_good _ d hd
    split at hL
    · next outs hruns =>
      obtain ⟨B, hB, h⟩ := Abs.grouped_sound rom (rr := rr)
        (t := { s with regs := { s.regs with pc := s.regs.pc + 1 }, late := s.armed }) (s1 := s1) hruns hL good.sim
        (fun _ => True) (fun _ _ => .inl rfl) hA.wf (fun i hi => (Abs.cellOk_congr A rr rfl).mpr (hA.cells i hi)) hA.sizeS
        (by show s.regs.pc + 1 = A.pc + 1; rw [hA.pc])
        hA.sp hA.a hA.x hA.y hA.ps hA.nmiOn hA.armed
        (fun hl => by have hl : s.armed = true := hl; rw [← hA.armed, hl]; rfl) hA.polled h2
      exact ⟨B, hB, Abs.holds_of_parts (t := { s with regs := { s.regs with pc := s.regs.pc + 1 }, late := s.armed }) hA.hot hA.age
        hA.nmis hA.pend hA.irq hA.dmc h⟩
    · next hruns =>
      split at hL
      · next hp =>
        simp only [Option.some.injEq] at hL
        subst hL
        refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
        obtain ⟨hq, hql, hqp, hqpc, hqsp⟩ := (good.quiet hp { s.regs with pc := s.regs.pc + 1 }).soft rom _
          { s with regs := { s.regs with pc := s.regs.pc + 1 }, late := s.armed } () s1 rfl h2
        obtain ⟨r1', _, hpost⟩ := (good.sim _ _ (d.agree_refl { s.regs with pc := s.regs.pc + 1 })).soft rom _
          { s with regs := { s.regs with pc := s.regs.pc + 1 }, late := s.armed } () s1 rfl h2
        obtain ⟨_, _, hpa, hpx, hpy, _, hpf, _⟩ := hpost
        obtain ⟨hram, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Soft.quiet_fields hq
        have hram : s1.ram = s.ram := hram
        have hpsA := hA.ps
        exact {
          pc := by
            show s1.regs.pc = A.pc + d.len
            rw [hqpc]; show s.regs.pc + 1 + (d.len - 1) = A.pc + d.len; rw [hA.pc]; bv_decide
          sp := by rw [hqsp]; exact hA.sp
          a := by
            show (if d.wa = true then AV.any else A.a).has s1.regs.a = true
            by_cases hw : d.wa = true
            · rw [ite_eq_left hw]; exact AV.has_any _
            · rw [ite_eq_right hw] at hpa ⊢; rw [hpa.1]; exact hA.a
          x := by
            show (if d.wx = true then AV.any else A.x).has s1.regs.x = true
            by_cases hw : d.wx = true
            · rw [ite_eq_left hw]; exact AV.has_any _
            · rw [ite_eq_right hw] at hpx ⊢; rw [hpx.1]; exact hA.x
          y := by
            show (if d.wy = true then AV.any else A.y).has s1.regs.y = true
            by_cases hw : d.wy = true
            · rw [ite_eq_left hw]; exact AV.has_any _
            · rw [ite_eq_right hw] at hpy ⊢; rw [hpy.1]; exact hA.y
          ps := by
            show (s1.regs.ps ^^^ A.ps) &&& ~~~(A.psU ||| d.wps) = 0
            have hpf : (s1.regs.ps ^^^ s.regs.ps) &&& ~~~d.wps = 0 := hpf
            bv_decide
          cells := fun i hi => (Abs.cellOk_congr A rr (by rw [hram])).mpr (hA.cells i hi)
          sizeS := by rw [hram]; exact hA.sizeS
          sizeR := hA.sizeR, sizeT := hA.sizeT, sizeM := hA.sizeM
          nmiOn := q2.trans hA.nmiOn
          armed := q3.trans hA.armed
          hot := q4.trans hA.hot
          age := fun n hn => by rw [q5]; exact hA.age n hn
          nmis := by rw [q6]; exact hA.nmis
          pend := fun hp => hA.pend (q7 ▸ hp)
          irq := q8.trans hA.irq
          late := fun hl => by
            show (A.armed || A.late) = true
            have hl' : s.armed = true := by
              rcases hql with e | e
              · rw [e] at hl; exact hl
              · rw [e] at hl; exact hl
            rw [← hA.armed, hl']; rfl
          polled := fun hb => hqp (hA.polled hb)
          dmc := q9.trans hA.dmc }
      · exact absurd hL (by simp)

theorem Abs.iSet_holds (A : Abs) (s : Soft) (hps : (s.regs.ps ^^^ A.ps) &&& ~~~A.psU = 0) (hi : A.iSet = true) :
    s.iClear = false := by
  simp only [Abs.iSet, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hi
  obtain ⟨hi1, hi2⟩ := hi
  rw [Bool.eq_false_iff]
  simp only [Soft.iClear, PSFlags.interrupt, beq_iff_eq, ne_eq]
  bv_decide

/-- The clock after an instruction. -/
theorem Abs.tick_sound {A B : Abs} {rr s s1 : Soft} (hA : A.holds rr s) (hB : B.holds rr s1) (hAi : A.iSet = true)
    (hBi : (Abs.tick A B).iSet = true) : (Abs.tick A B).holds rr (s.tick s1) := by
  exact {
    pc := hB.pc, sp := hB.sp, a := hB.a, x := hB.x, y := hB.y, ps := hB.ps, cells := hB.cells, sizeS := hB.sizeS
    sizeR := hB.sizeR, sizeT := hB.sizeT, sizeM := hB.sizeM, nmiOn := hB.nmiOn, armed := hB.armed
    hot := by
      show (if s1.nmiOn then 2 else s1.hot - 1) = (if B.nmiOn then 2 else B.hot - 1)
      rw [hB.nmiOn, hB.hot]
    age := by
      intro n hn
      show s1.age + 1 = n ∧ n < Soft.gap
      have hn : (match B.age with | some n => if n + 1 < Soft.gap then some (n + 1) else none | none => none) = some n := hn
      cases hb : B.age with
      | none => rw [hb] at hn; simp at hn
      | some m =>
        rw [hb] at hn
        simp only [] at hn
        split at hn
        · simp only [Option.some.injEq] at hn
          obtain ⟨e, _⟩ := hB.age m hb
          omega
        · simp at hn
    nmis := hB.nmis
    pend := fun hp => by
      have hp : (s1.late || (decide (0 < s.hot) && (decide (Soft.gap ≤ s.age) || s1.dmc))) = true := hp
      rw [hB.dmc, Bool.or_false] at hp
      show (B.late || (decide (0 < A.hot) && A.age.isNone)) = true
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hp ⊢
      rcases hp with hp | ⟨hc1, hc2⟩
      · exact .inl (hB.late hp)
      · refine .inr ⟨hA.hot ▸ hc1, ?_⟩
        cases hage : A.age with
        | none => rfl
        | some n =>
          obtain ⟨e, hn⟩ := hA.age n hage
          omega
    late := fun hl => Bool.noConfusion (hl : false = true)
    polled := hB.polled
    dmc := hB.dmc
    irq := by
      show (s.iClear || s1.iClear) = false
      rw [Abs.iSet_holds A s hA.ps hAi, Abs.iSet_holds (Abs.tick A B) s1 hB.ps hBi]
      rfl }

/-- The interrupt sequence, taken as an NMI. -/
theorem Abs.nmi_sound {rom : ByteArray} {A : Abs} {L : List Abs} {rr s s2 : Soft} (hL : A.nmi rom = some L)
    (hA : A.holds rr s) (hs : Cpu.irq.soft rom (· = true) s () s2) : ∃ C ∈ L, C.holds rr s2.taken := by
  unfold Abs.nmi at hL
  split at hL
  · exact absurd hL (by simp)
  · next outs hruns =>
    obtain ⟨L0, hL0, rfl⟩ := Option.map_eq_some_iff.mp hL
    obtain ⟨B, hB, h⟩ := Abs.grouped_sound rom (rr := rr) (t := s) (s1 := s2) hruns hL0 Dep.irq_good.sim
      (· = true) (fun b hb => .inr (congrArg some (Eq.symm hb))) hA.wf hA.cells hA.sizeS hA.pc hA.sp hA.a hA.x hA.y hA.ps hA.nmiOn
      hA.armed (fun hl => by rw [hA.late hl]; simp) hA.polled hs
    have hB' := Abs.holds_of_parts hA.hot hA.age hA.nmis hA.pend hA.irq hA.dmc h
    refine ⟨B.taken, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
    exact {
      pc := hB'.pc, sp := hB'.sp, a := hB'.a, x := hB'.x, y := hB'.y, ps := hB'.ps, cells := hB'.cells
      sizeS := hB'.sizeS, sizeR := hB'.sizeR, sizeT := hB'.sizeT, sizeM := hB'.sizeM, nmiOn := hB'.nmiOn
      armed := rfl, hot := hB'.hot
      age := fun n hn => by
        have hn : some 0 = some n := hn
        simp only [Option.some.injEq] at hn
        subst hn
        exact ⟨rfl, by decide⟩
      nmis := by
        show B.nmisMin + (if B.polled then 1 else 0) ≤ s2.nmis + (if s2.polled then 1 else 0)
        have h1 := hB'.nmis
        have h2 := hB'.polled
        by_cases hb : B.polled = true
        · rw [hb, h2 hb]; simp; exact h1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          split <;> omega
      pend := fun hp => Bool.noConfusion (hp : false = true)
      irq := rfl
      late := fun hl => Bool.noConfusion (hl : false = true)
      polled := fun hl => Bool.noConfusion (hl : false = true)
      dmc := hB'.dmc }

/-- One step of the machine from a state `A` stands for leads to a state one of
`A.step`'s answers stands for. -/
theorem Abs.step_sound {rom : ByteArray} {A : Abs} {L : List Abs} {rr s u : Soft} (hL : A.step rom = some L)
    (hA : A.holds rr s) (hstep : Soft.Step rom s u) : ∃ B ∈ L, B.holds rr u := by
  unfold Abs.step at hL
  split at hL
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hpc, hAi⟩ := hcond
    split at hL
    · exact absurd hL (by simp)
    · next succs hsuccs =>
      split at hL
      · next hall =>
        cases hstep with
        | instr hs =>
          obtain ⟨B, hB, hBh⟩ := Abs.instrSuccs_sound hsuccs hA hpc hs
          have hmem : Abs.tick A B ∈ succs.map (Abs.tick A) := List.mem_map.mpr ⟨B, hB, rfl⟩
          have hBi := List.all_eq_true.mp hall _ hmem
          have hres := Abs.tick_sound hA hBh hAi hBi
          split at hL
          · obtain ⟨nl, _, rfl⟩ := Option.map_eq_some_iff.mp hL
            exact ⟨_, List.mem_append_left _ hmem, hres⟩
          · simp only [Option.some.injEq] at hL; subst hL; exact ⟨_, hmem, hres⟩
        | nmi hp hs =>
          have hpA := hA.pend hp
          rw [ite_eq_left hpA] at hL
          obtain ⟨nl, hnl, rfl⟩ := Option.map_eq_some_iff.mp hL
          obtain ⟨C, hC, hCh⟩ := Abs.nmi_sound hnl hA hs
          exact ⟨C, List.mem_append_right _ hC, hCh⟩
        | irq hi hs => exact absurd hi (by rw [hA.irq]; simp)
      · exact absurd hL (by simp)
  · exact absurd hL (by simp)

/-! ## One state under another -/

theorem allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin; exact h.1
    · exact ih h.2 i (by omega)

theorem Abs.cellSub_sound {A B : Abs} {rr s : Soft} {i : Nat} (h : A.cellSub B i = true) (hA : A.cellOk rr s i) :
    B.cellOk rr s i := by
  unfold Abs.cellSub at h
  unfold Abs.cellOk at hA ⊢
  generalize A.tag[i]! = ta at h hA
  generalize B.tag[i]! = tb at h ⊢
  simp only [] at h
  by_cases hb1 : (tb == 1) = true
  · have hb1' : tb = 1 := by simpa using hb1
    subst hb1'
    simp
  · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hb2 : (tb == 2) = true
    · have hb2' : tb = 2 := by simpa using hb2
      subst hb2'
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
      subst h
      simpa using hA
    · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb0 : (tb == 0) = true
      · have hb0' : tb = 0 := by simpa using hb0
        subst hb0'
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at hA
        rw [hA, h2]
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hb3 : ¬tb < 3 := by
          simp only [beq_iff_eq] at hb0 hb1 hb2
          bv_decide
        simp only [hb3, ↓reduceIte]
        by_cases ha0 : (ta == 0) = true
        · simp only [ha0, ↓reduceIte] at h hA
          rw [hA]; exact h
        · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h hA
          by_cases ha3 : ta < 3
          · simp [ha3] at h
          · simp only [ha3, ↓reduceIte] at h hA
            exact BSet.subset_mem h hA

/-- If `A` is under `B`, every state of `A` is a state of `B`. -/
theorem Abs.sub_sound {A B : Abs} {rr s : Soft} (h : A.sub B = true) (hA : A.holds rr s) : B.holds rr s := by
  simp only [Abs.sub, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hsp⟩, hnmiOn⟩, harmed⟩, hhot⟩, hpend⟩, hsr⟩, hst⟩, hsm⟩, hage⟩, hnmis⟩, ha⟩, hx⟩, hy⟩, hu⟩,
    hps⟩, hcells⟩, hlate⟩, hpoll⟩ := h
  have hApS := hA.ps
  exact {
    pc := hA.pc.trans hpc, sp := hA.sp.trans hsp
    a := AV.has_sub ha hA.a, x := AV.has_sub hx hA.x, y := AV.has_sub hy hA.y
    ps := by bv_decide
    cells := fun i hi => Abs.cellSub_sound (allBelow_spec hcells i hi) (hA.cells i hi)
    sizeS := hA.sizeS, sizeR := hsr, sizeT := hst, sizeM := hsm
    nmiOn := hA.nmiOn.trans hnmiOn, armed := hA.armed.trans harmed, hot := hA.hot.trans hhot
    age := fun n hn => by
      rcases hage with hage | hage
      · rw [hage] at hn; exact absurd hn (by simp)
      · exact hA.age n (hage ▸ hn)
    nmis := Nat.le_trans hnmis hA.nmis
    pend := fun hp => hpend ▸ hA.pend hp
    irq := hA.irq
    late := fun hl => by
      have := hA.late hl
      rw [this] at hlate
      simpa using hlate
    polled := fun hb => by
      rw [hb] at hpoll
      exact hA.polled (by simpa using hpoll)
    dmc := hA.dmc }

end NES
