import NES.DepSound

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
      exact ih _ s b s2
    · simp only [Prog.bind, Prog.soft, hm, ↓reduceIte, Bool.false_eq_true]
      constructor
      · rintro ⟨v, h⟩
        obtain ⟨a, s1, h1, h2⟩ := (ih v s b s2).mp h
        exact ⟨a, s1, ⟨v, h1⟩, h2⟩
      · rintro ⟨a, s1, ⟨v, h1⟩, h2⟩
        exact ⟨v, (ih v s b s2).mpr ⟨a, s1, h1, h2⟩⟩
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
      exact ih _ s a s1 h
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨v, h⟩ := h; exact ih v s a s1 h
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
      exact ih _ s a s1 hr hs
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      obtain ⟨v, hs⟩ := hs
      obtain ⟨r1', h1, h2⟩ := ih v s a s1 hr hs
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
      s1 = { s with regs := s1.regs } ∧ Q s1.regs := by
  induction h with
  | done a hq =>
    intro s a' s1 hr hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨rfl, hr ▸ hq⟩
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
      exact ih _ s a s1 hr hs
    · simp only [Prog.soft, hm, ↓reduceIte, Bool.false_eq_true] at hs
      obtain ⟨v, hs⟩ := hs; exact ih v s a s1 hr hs

/-! ## What an abstract state stands for -/

theorem Array.get!_set!_self {α} [Inhabited α] (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, h]

theorem Array.get!_set!_ne {α} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h]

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
  age : ∀ n, A.age = some n → s.age = n ∧ n < 16
  nmis : A.nmisMin ≤ s.nmis
  pend : s.pend = true → A.pend = true
  irq : s.irqOk = false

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

theorem Mid.start (s : Soft) (h : s.ram.size = 2048) : Mid s [] s.regs s :=
  ⟨rfl, fun _ _ => rfl, h, rfl, by simp [Log.ctl], rfl, rfl, rfl, rfl, rfl⟩

theorem Mid.setRegs {s : Soft} {l : Log} {r : Regs} {t : Soft} (h : Mid s l r t) (r' : Regs) :
    Mid s l r' { t with regs := r' } :=
  ⟨rfl, h.ram, h.size, h.nmiOn, h.armed, h.hot, h.age, h.nmis, h.pend, h.irq⟩

theorem Mid.poke {s : Soft} {l : Log} {r : Regs} {t : Soft} (h : Mid s l r t) (addr : UInt16) (v : UInt8) :
    Mid s ((addr, v) :: l) r (t.poke addr v) := by
  unfold Soft.poke
  by_cases ha : addr < 0x2000
  · simp only [ha, ↓reduceIte]
    refine ⟨h.regs, ?_, ?_, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq⟩
    · intro i hi
      show (t.ram.set! (addr &&& 0x07FF).toNat v)[i]! = _
      rw [ByteArray.getElem!_set! _ _ _ _ (by rw [h.size]; exact ramIdx_lt addr)]
      by_cases hi' : (addr &&& 0x07FF).toNat = i
      · simp [Log.find, ha, hi']
      · rw [if_neg hi', h.ram i hi]
        simp only [Log.find, ha, decide_true, Bool.true_and, beq_iff_eq, hi', ↓reduceIte]
    · show (t.ram.set! _ v).size = 2048
      rw [ByteArray.size_set!]; exact h.size
    · simp only [Log.ctl, ha, ↓reduceIte]; exact h.nmiOn
    · simp only [Log.ctl, ha, ↓reduceIte]; exact h.armed
  · simp only [ha, ↓reduceIte]
    by_cases hc : (addr < 0x4000 && addr &&& 7 == 0) = true
    · simp only [hc, ↓reduceIte]
      refine ⟨h.regs, ?_, h.size, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq⟩
      · intro i hi
        simp only [Log.find, ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact h.ram i hi
      · simp [Log.ctl, ha, hc]
      · simp only [Log.ctl, ha, hc, ↓reduceIte, List.any_cons]
        show (t.armed || v &&& 0x80 != 0) = _
        rw [h.armed]
        cases s.armed <;> cases (v &&& 0x80 != 0) <;> simp
    · simp only [hc, ↓reduceIte]
      refine ⟨h.regs, ?_, h.size, ?_, ?_, h.hot, h.age, h.nmis, h.pend, h.irq⟩
      · intro i hi
        simp only [Log.find, ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact h.ram i hi
      · simp only [Log.ctl, ha, hc, ↓reduceIte]; exact h.nmiOn
      · simp only [Log.ctl, ha, hc, ↓reduceIte]; exact h.armed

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
    ∀ (r : Regs) (l : Log) (pk sn : List (Nat × UInt8)) (st st' : List Out × Nat),
      A.walk rom nmi budget p r l pk sn st = some st' → ∀ o ∈ st.1, o ∈ st'.1 := by
  induction p with
  | done a =>
    intro r l pk sn st st' h o ho
    obtain ⟨acc, n⟩ := st
    simp only [Abs.walk] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      rw [← h]; exact List.mem_cons_of_mem _ ho
  | getRegs k ih => intro r l pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ h
  | setRegs r' k ih => intro r l pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ h
  | read addr k ih =>
    intro r l pk sn st st' h
    simp only [Abs.walk] at h
    split at h
    · exact ih _ _ _ _ _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ st st' h) _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ st st' h) _ _ _ h
    · exact foldlM_mono (fun st v st' h => ih v _ _ _ _ st st' h) _ _ _ h
  | write addr v k ih => intro r l pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ h
  | cycle k ih => intro r l pk sn st st' h; simp [Abs.walk] at h
  | takeNmi k ih =>
    intro r l pk sn st st' h
    cases nmi with
    | none => simp [Abs.walk] at h
    | some b => simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ h
  | quirk q k ih => intro r l pk sn st st' h; simp only [Abs.walk] at h; exact ih _ _ _ _ _ _ _ h

/-- Every run of the machine is one of the analyser's runs. -/
theorem Abs.walk_complete {α} (rom : ByteArray) (A : Abs) (nmi : Option Bool) (budget : Nat) {rr s : Soft}
    (hc : ∀ i, i < 2048 → A.cellOk rr s i) (nmiP : Bool → Prop) (hn : ∀ b, nmiP b → nmi = some b)
    (p : Prog α) :
    ∀ (t : Soft) (a : α) (s1 : Soft) (r : Regs) (l : Log) (pk sn : List (Nat × UInt8)) (st st' : List Out × Nat),
      p.soft rom nmiP t a s1 → Mid s l r t → Agree s pk → Agree s sn →
      A.walk rom nmi budget p r l pk sn st = some st' →
      ∃ o ∈ st'.1, Mid s o.log o.regs s1 ∧ Agree s o.picks := by
  induction p with
  | done a =>
    intro t a' s1 r l pk sn st st' hs hm hpk hsn h
    obtain ⟨acc, n⟩ := st
    obtain ⟨_, rfl⟩ := hs
    simp only [Abs.walk] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact ⟨⟨r, l, pk⟩, List.mem_cons_self, hm, hpk⟩
  | getRegs k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    simp only [Abs.walk] at h
    have hs : (k t.regs).soft rom nmiP t a s1 := hs
    rw [hm.regs] at hs
    exact ih r t a s1 r l pk sn st st' hs hm hpk hsn h
  | setRegs r' k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    simp only [Abs.walk] at h
    exact ih () { t with regs := r' } a s1 r' l pk sn st st' hs (hm.setRegs r') hpk hsn h
  | read addr k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    have hv : ∃ v, (Soft.isMem addr = true → v = t.peek rom addr) ∧ (k v).soft rom nmiP t a s1 := by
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
      exact ih v t a s1 r l pk sn st st' hs hm hpk hsn h
    · next vs hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st v st' h => A.walk_mono rom nmi budget (k v) _ _ _ _ st st' h) v
        (fun st st' h => ih v t a s1 r l pk sn st st' hs hm hpk hsn h) vs st st' hrv h
    · next i hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st w st' h => A.walk_mono rom nmi budget (k w) r l pk ((i, w) :: sn) st st' h) v
        (fun st st' h => ih v t a s1 r l pk _ st st' hs hm hpk (hsn.cons hrv) h) _ st st' (BSet.mem_bytes v) h
    · next i vs hw =>
      rw [hw] at hrv
      exact foldlM_hit (fun st w st' h => A.walk_mono rom nmi budget (k w) r l ((i, w) :: pk) sn st st' h) v
        (fun st st' h => ih v t a s1 r l _ sn st st' hs hm (hpk.cons hrv.2) hsn h) vs st st' hrv.1 h
  | write addr v k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    simp only [Abs.walk] at h
    exact ih () (t.poke addr v) a s1 r _ pk sn st st' hs (hm.poke addr v) hpk hsn h
  | cycle k ih => intro t a s1 r l pk sn st st' hs hm hpk hsn h; simp [Abs.walk] at h
  | takeNmi k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    obtain ⟨b, hb, hs⟩ := hs
    have hnb := hn b hb
    subst hnb
    simp only [Abs.walk] at h
    exact ih b t a s1 r l pk sn st st' hs hm hpk hsn h
  | quirk q k ih =>
    intro t a s1 r l pk sn st st' hs hm hpk hsn h
    simp only [Abs.walk] at h
    exact ih () t a s1 r l pk sn st st' hs hm hpk hsn h

end NES
