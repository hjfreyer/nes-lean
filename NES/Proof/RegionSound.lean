import NES.Proof.AbsSound

/-! # A checked region covers every run

`Region.chain_reach`: if a chain of regions passes its checks and the routine summaries
pass theirs, then what the regions' `ok` says holds in every state the machine can reach
from the chain's first state, up to the limit on NMIs. -/

namespace NES

/-! ## Steps and the NMI count -/

theorem Soft.Step.nmis_le {rom : ByteArray} {s u : Soft} (h : Soft.Step rom s u) : s.nmis ≤ u.nmis := by
  cases h with
  | instr hs => exact Nat.le_of_eq (Prog.soft_frame rom _ _ _ _ _ hs).2.2.1.symm
  | nmi _ hs =>
    show s.nmis ≤ _ + _
    rw [(Prog.soft_frame rom _ _ _ _ _ hs).2.2.1]
    exact Nat.le_add_right _ _
  | irq _ hs => exact Nat.le_of_eq (Prog.soft_frame rom _ _ _ _ _ hs).2.2.1.symm

theorem Soft.Step.nmis_eq {rom : ByteArray} {s u : Soft} (h : Soft.Step rom s u) (hp : s.pend = false)
    (hi : s.irqOk = false) : u.nmis = s.nmis := by
  cases h with
  | instr hs => exact (Prog.soft_frame rom _ _ _ _ _ hs).2.2.1
  | nmi hp' _ => rw [hp] at hp'; exact Bool.noConfusion hp'
  | irq hi' _ => rw [hi] at hi'; exact Bool.noConfusion hi'

theorem Soft.Reach.inv {rom : ByteArray} (I : Soft → Prop) (hstep : ∀ t u, I t → Soft.Step rom t u → I u)
    {s t : Soft} (h : Soft.Reach rom s t) : I s → I t := by
  induction h with
  | refl => exact id
  | step _ hs ih => exact fun h0 => hstep _ _ (ih h0) hs

/-! ## Summaries -/

/-- What a summary promises. `In c t`: the routine was entered in state `c` and has got
to `t` without returning. -/
structure Summary.ValidWith (rom : ByteArray) (U : Summary) (In : Soft → Soft → Prop) : Prop where
  enter : ∀ {A : Abs} {rr c : Soft}, U.applies A = true → A.holds rr c → In c c
  step : ∀ {c t u : Soft}, In c t → Soft.Step rom t u → In c u ∨ U.exit.holds c u
  nmis : ∀ {c t : Soft}, In c t → t.nmis = c.nmis
  keep : ∀ {c t : Soft}, In c t → ∀ k ∈ U.keep, k < 2048 → t.ram[k]! = c.ram[k]!

def Summary.Valid (rom : ByteArray) (U : Summary) : Prop := ∃ In, U.ValidWith rom In

theorem Abs.cellOk_of_eq {A B : Abs} {i : Nat} (h1 : B.tag[i]! = A.tag[i]!) (h2 : B.ram[i]! = A.ram[i]!)
    (h3 : B.small[i]! = A.small[i]!) (rr s : Soft) : B.cellOk rr s i ↔ A.cellOk rr s i := by
  unfold Abs.cellOk
  rw [h1, h2, h3]

theorem Summary.applyCell_spec (X B : Abs) (n : Nat) (hB : B.wf) (hn : n < 2048) :
    (Summary.applyCell X B n).wf ∧ B.sameBut (Summary.applyCell X B n) ∧
    (∀ j, j ≠ n → (Summary.applyCell X B n).tag[j]! = B.tag[j]! ∧ (Summary.applyCell X B n).ram[j]! = B.ram[j]! ∧
      (Summary.applyCell X B n).small[j]! = B.small[j]!) ∧
    (∀ rr c u : Soft, X.cellOk c u n → B.cellOk rr c n → (Summary.applyCell X B n).cellOk rr u n) := by
  unfold Summary.applyCell
  by_cases h2 : (X.tag[n]! == 2) = true
  · rw [ite_eq_left h2]
    refine ⟨hB, .refl B, fun j _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intro rr c u hX hBc
    have h2' : X.tag[n]! = 2 := by simpa using h2
    have : u.ram[n]! = c.ram[n]! := by
      unfold Abs.cellOk at hX
      rw [h2'] at hX
      simpa using hX
    exact (Abs.cellOk_congr B rr this).mpr hBc
  · rw [ite_eq_right h2]
    by_cases h0 : (X.tag[n]! == 0) = true
    · rw [ite_eq_left h0]
      refine ⟨Abs.setKnown_wf hB _ _, Abs.setKnown_sameBut _ _ _, fun j hj => ⟨?_, ?_, rfl⟩, ?_⟩
      · exact ByteArray.getElem!_set!_ne B.tag n j 0 (Ne.symm hj)
      · exact ByteArray.getElem!_set!_ne B.ram n j _ (Ne.symm hj)
      · intro rr c u hX _
        rw [Abs.cellOk_setKnown_self hB hn]
        have h0' : X.tag[n]! = 0 := by simpa using h0
        unfold Abs.cellOk at hX
        rw [h0'] at hX
        simpa using hX
    · rw [ite_eq_right h0]
      by_cases h1 : (X.tag[n]! == 1) = true
      · rw [ite_eq_left h1]
        refine ⟨⟨hB.1, ?_, hB.2.2⟩, .refl B, fun j hj => ⟨?_, rfl, rfl⟩, ?_⟩
        · show (B.tag.set! n 1).size = 2048
          rw [ByteArray.size_set!]; exact hB.2.1
        · exact ByteArray.getElem!_set!_ne B.tag n j 1 (Ne.symm hj)
        · intro rr c u _ _
          unfold Abs.cellOk
          simp only []
          rw [ByteArray.getElem!_set!_self _ _ _ (by rw [hB.2.1]; exact hn)]
          simp
      · rw [ite_eq_right h1]
        refine ⟨⟨hB.1, ?_, ?_⟩, .refl B, fun j hj => ⟨?_, rfl, ?_⟩, ?_⟩
        · show (B.tag.set! n 3).size = 2048
          rw [ByteArray.size_set!]; exact hB.2.1
        · show (B.small.set! n _).size = 2048
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hB.2.2
        · exact ByteArray.getElem!_set!_ne B.tag n j 3 (Ne.symm hj)
        · exact Array.get!_set!_ne B.small n j _ (Ne.symm hj)
        · intro rr c u hX _
          unfold Abs.cellOk at hX ⊢
          simp only []
          rw [ByteArray.getElem!_set!_self _ _ _ (by rw [hB.2.1]; exact hn),
            Array.get!_set!_self _ _ _ (by rw [hB.2.2]; exact hn)]
          generalize X.tag[n]! = tx at h0 h1 h2 hX
          have h3 : ¬tx < 3 := by
            simp only [beq_iff_eq] at h0 h1 h2
            bv_decide
          simp only [h0, h3, Bool.false_eq_true, ↓reduceIte] at hX
          simpa using hX

theorem Summary.apply_fold (X A : Abs) {rr c u : Soft} (hX : ∀ i, i < 2048 → X.cellOk c u i)
    (hA : ∀ i, i < 2048 → A.cellOk rr c i) :
    ∀ n, n ≤ 2048 → ∀ B : Abs, B.wf → (∀ i, n ≤ i → i < 2048 → B.cellOk rr u i) →
      (∀ i, i < n → B.tag[i]! = A.tag[i]! ∧ B.ram[i]! = A.ram[i]! ∧ B.small[i]! = A.small[i]!) →
      (foldBelow (Summary.applyCell X) n B).wf ∧ B.sameBut (foldBelow (Summary.applyCell X) n B) ∧
      ∀ i, i < 2048 → (foldBelow (Summary.applyCell X) n B).cellOk rr u i := by
  intro n
  induction n with
  | zero => intro _ B hB hc _; exact ⟨hB, .refl B, fun i hi => hc i (Nat.zero_le i) hi⟩
  | succ n ih =>
    intro hn B hB hc he
    obtain ⟨hw, hs, hne, hself⟩ := Summary.applyCell_spec X B n hB (by omega)
    obtain ⟨e1, e2, e3⟩ := he n (Nat.lt_succ_self n)
    have hBn : B.cellOk rr c n := (Abs.cellOk_of_eq e1 e2 e3 rr c).mpr (hA n (by omega))
    have := ih (by omega) (Summary.applyCell X B n) hw
      (fun i hi hi2 => by
        by_cases hin : i = n
        · subst hin; exact hself rr c u (hX i hi2) hBn
        · obtain ⟨a1, a2, a3⟩ := hne i hin
          exact (Abs.cellOk_of_eq a1 a2 a3 rr u).mpr (hc i (by omega) hi2))
      (fun i hi => by
        obtain ⟨a1, a2, a3⟩ := hne i (by omega)
        obtain ⟨b1, b2, b3⟩ := he i (by omega)
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩)
    exact ⟨this.1, hs.trans this.2.1, this.2.2⟩

set_option maxRecDepth 8000 in
/-- The routine was entered in `c`, one of `A`'s states, and returned in `u`, one of the
summary's exit states relative to `c`: then `u` is one of the states of `U.apply A`. -/
theorem Summary.apply_sound {U : Summary} {A : Abs} {rr c u : Soft} (hA : A.holds rr c) (hX : U.exit.holds c u)
    (hn : c.nmis ≤ u.nmis) : (U.apply A).holds rr u := by
  have key := Summary.apply_fold U.exit A hX.cells hA.cells 2048 (Nat.le_refl _)
    { A with a := U.exit.a, x := U.exit.x, y := U.exit.y, sp := U.exit.sp, pc := U.exit.pc, ps := U.exit.ps,
             psU := U.exit.psU, nmiOn := U.exit.nmiOn, armed := U.exit.armed, hot := U.exit.hot, age := none,
             pend := U.exit.pend, late := U.exit.late, polled := U.exit.polled }
    hA.wf (fun i h1 h2 => absurd h2 (by omega)) (fun i _ => ⟨rfl, rfl, rfl⟩)
  obtain ⟨hw, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩, hc⟩ := key
  unfold Summary.apply
  exact {
    pc := hX.pc.trans s5.symm, sp := hX.sp.trans s4.symm
    a := by rw [s1]; exact hX.a
    x := by rw [s2]; exact hX.x
    y := by rw [s3]; exact hX.y
    ps := by rw [s6, s7]; exact hX.ps
    cells := hc
    sizeS := hX.sizeS, sizeR := hw.1, sizeT := hw.2.1, sizeM := hw.2.2
    nmiOn := hX.nmiOn.trans s8.symm, armed := hX.armed.trans s9.symm, hot := hX.hot.trans s10.symm
    age := fun n hn' => by rw [s11] at hn'; exact absurd hn' (by simp)
    nmis := by rw [s12]; exact Nat.le_trans hA.nmis hn
    pend := fun hp => by rw [s13]; exact hX.pend hp
    irq := hX.irq
    late := fun hl => by rw [s14]; exact hX.late hl
    polled := fun hb => by rw [s15] at hb; exact hX.polled hb
    dmc := hX.dmc }

/-! ## One region -/

/-- `A` has been followed one step, and every branch from there checked. -/
def Region.Exp (R : Region) (nodes exits : List Abs) (A : Abs) : Prop :=
  R.ok A = true ∧ R.stop A = false ∧ A.nmisMin ≤ R.limit ∧
  ∃ L, R.next A = some L ∧ ∀ B ∈ L, ∃ f, R.chase nodes exits f B = true

theorem Region.node_exp {R : Region} {nodes exits : List Abs} {fuel : Nat} (h : R.check nodes exits fuel = true)
    {N : Abs} (hN : N ∈ nodes) : R.Exp nodes exits N := by
  have h := List.all_eq_true.mp h N hN
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · exact absurd h4 (by simp)
  · next L hL => exact ⟨h1, h2, h3, L, hL, fun B hB => ⟨fuel, List.all_eq_true.mp h4 B hB⟩⟩

/-- What a passed chase says of a state the chased `B` stands for. -/
theorem Region.chase_sound {R : Region} {nodes exits : List Abs} {fuel : Nat}
    (hc : R.check nodes exits fuel = true) {f : Nat} {B : Abs} (h : R.chase nodes exits f B = true)
    {rr t : Soft} (hB : B.holds rr t) :
    (R.ok B = true ∧ R.limit < B.nmisMin) ∨ (∃ X ∈ exits, X.holds rr t) ∨
      ∃ A, R.Exp nodes exits A ∧ A.holds rr t := by
  cases f with
  | zero => exact absurd h (by simp [Region.chase])
  | succ f =>
    rw [Region.chase, Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    by_cases hl : B.nmisMin > R.limit
    · exact .inl ⟨hok, hl⟩
    · rw [ite_eq_right hl] at h
      by_cases hs : R.stop B = true
      · rw [ite_eq_left hs] at h
        obtain ⟨X, hX, hsub⟩ := List.any_eq_true.mp h
        exact .inr (.inl ⟨X, hX, Abs.sub_sound hsub hB⟩)
      · rw [ite_eq_right hs] at h
        by_cases hn : nodes.any B.sub = true
        · obtain ⟨N, hN, hsub⟩ := List.any_eq_true.mp hn
          exact .inr (.inr ⟨N, R.node_exp hc hN, Abs.sub_sound hsub hB⟩)
        · rw [ite_eq_right hn] at h
          split at h
          · exact absurd h (by simp)
          · next L hL =>
            exact .inr (.inr ⟨B, ⟨hok, by simpa using hs, Nat.le_of_not_lt hl, L, hL,
              fun C hC => ⟨f, List.all_eq_true.mp h C hC⟩⟩, hB⟩)

/-- The machine is somewhere in the region: in a state one of the followed states stands
for, or inside a summarised routine called from such a state. -/
def Region.At (R : Region) (nodes exits : List Abs) (rr t : Soft) : Prop :=
  ∃ A, R.Exp nodes exits A ∧
    (A.holds rr t ∨ ∃ U In c, R.sums.find? (·.applies A) = some U ∧ U.ValidWith R.rom In ∧ A.holds rr c ∧ In c t)

/-- A step from inside the region stays inside, or reaches an exit, or passes the limit. -/
theorem Region.At.step {R : Region} {nodes exits : List Abs} {fuel : Nat}
    (hc : R.check nodes exits fuel = true) (hv : ∀ U ∈ R.sums, U.Valid R.rom) {rr t u : Soft}
    (h : R.At nodes exits rr t) (hs : Soft.Step R.rom t u) :
    (∃ B, R.ok B = true ∧ R.limit < B.nmisMin ∧ B.holds rr u) ∨ (∃ X ∈ exits, X.holds rr u) ∨
      R.At nodes exits rr u := by
  obtain ⟨A, hE, h⟩ := h
  have hE' := hE
  obtain ⟨hok, hstop, hlim, L, hL, hch⟩ := hE'
  have chased : ∀ B ∈ L, B.holds rr u →
      (∃ B, R.ok B = true ∧ R.limit < B.nmisMin ∧ B.holds rr u) ∨ (∃ X ∈ exits, X.holds rr u) ∨
        R.At nodes exits rr u := by
    intro B hB hBh
    obtain ⟨f, hf⟩ := hch B hB
    rcases R.chase_sound hc hf hBh with ⟨a, b⟩ | h | ⟨A', hE', hA'⟩
    · exact .inl ⟨B, a, b, hBh⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨A', hE', .inl hA'⟩)
  have key : ∀ (U : Summary) (In : Soft → Soft → Prop) (c : Soft), R.sums.find? (·.applies A) = some U →
      U.ValidWith R.rom In → A.holds rr c → In c t →
      (∃ B, R.ok B = true ∧ R.limit < B.nmisMin ∧ B.holds rr u) ∨ (∃ X ∈ exits, X.holds rr u) ∨
        R.At nodes exits rr u := by
    intro U In c hf hV hAc hin
    rcases hV.step hin hs with h' | hX
    · exact .inr (.inr ⟨A, hE, .inr ⟨U, In, c, hf, hV, hAc, h'⟩⟩)
    · have hn : c.nmis ≤ u.nmis := by
        have := hV.nmis hin
        have := hs.nmis_le
        omega
      have hap := Summary.apply_sound hAc hX hn
      have hL' : L = [U.apply A] := by
        unfold Region.next at hL
        rw [hf] at hL
        exact (Option.some.inj hL).symm
      exact chased _ (by rw [hL']; exact List.mem_singleton.mpr rfl) hap
  rcases h with hA | ⟨U, In, c, hf, hV, hAc, hin⟩
  · cases hfind : R.sums.find? (·.applies A) with
    | none =>
      unfold Region.next at hL
      rw [hfind] at hL
      obtain ⟨B, hB, hBh⟩ := Abs.step_sound hL hA hs
      exact chased B hB hBh
    | some U =>
      obtain ⟨In, hV⟩ := hv U (List.mem_of_find?_eq_some hfind)
      exact key U In t hfind hV hA (hV.enter (List.find?_some (p := fun V : Summary => V.applies A) hfind) hA)
  · exact key U In c hf hV hAc hin

/-! ## A summary that passes its check is right -/

theorem Summary.applies_holds {U : Summary} {A : Abs} {rr c : Soft} (hE : U.entry.sub U.entry = true)
    (h0 : U.entry.nmisMin = 0) (h : U.applies A = true) (hA : A.holds rr c) : U.entry.holds c c := by
  simp only [Abs.sub, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsr⟩, hst⟩, hsm⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hE
  simp only [Summary.applies, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hsp⟩, hnmiOn⟩, harmed⟩, hhot⟩, hpend⟩, hage⟩, ha⟩, hx⟩, hy⟩, hu⟩, hps⟩, hcells⟩, hlate⟩, hpoll⟩ := h
  have hApS := hA.ps
  exact {
    pc := hA.pc.trans hpc, sp := hA.sp.trans hsp
    a := AV.has_sub ha hA.a, x := AV.has_sub hx hA.x, y := AV.has_sub hy hA.y
    ps := by bv_decide
    cells := fun i hi => by
      have hc : (if U.entry.tag[i]! = 2 then true else if U.entry.tag[i]! = 0 then
          A.tag[i]! == 0 && A.ram[i]! == U.entry.ram[i]! else false) = true := allBelow_spec hcells i hi
      have hAc := hA.cells i hi
      unfold Abs.cellOk at hAc ⊢
      generalize U.entry.tag[i]! = te at hc ⊢
      by_cases h2 : te = 2
      · subst h2
        simp
      · rw [ite_eq_right h2] at hc
        by_cases h0 : te = 0
        · subst h0
          simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
          rw [hc.1] at hAc
          simp only [beq_self_eq_true, ↓reduceIte] at hAc ⊢
          rw [hAc, hc.2]
        · rw [ite_eq_right h0] at hc
          exact Bool.noConfusion hc
    sizeS := hA.sizeS, sizeR := hsr, sizeT := hst, sizeM := hsm
    nmiOn := hA.nmiOn.trans hnmiOn, armed := hA.armed.trans harmed, hot := hA.hot.trans hhot
    age := fun n hn => by rw [hage] at hn; exact absurd hn (by simp)
    nmis := by rw [h0]; exact Nat.zero_le _
    pend := fun hp => hpend ▸ hA.pend hp
    irq := hA.irq
    late := fun hl => by
      have := hA.late hl
      rw [this] at hlate
      simpa using hlate
    polled := fun hb => by rw [← hpoll] at hb; exact hA.polled hb
    dmc := hA.dmc }

/-- Inside a summary's region no interrupt can be taken and the kept bytes are as they
were on entry. -/
theorem Summary.region_at {rom : ByteArray} {keep : List Nat} {pc : UInt16} {sp : UInt8} {nodes exits : List Abs}
    {c t : Soft} (h : (Summary.region rom keep pc sp).At nodes exits c t) :
    t.pend = false ∧ t.irqOk = false ∧ ∀ k ∈ keep, k < 2048 → t.ram[k]! = c.ram[k]! := by
  obtain ⟨A, ⟨hok, _⟩, h⟩ := h
  rcases h with hA | ⟨U, In, c', hf, _⟩
  · have hok : (!A.pend && A.nmisMin == 0 && keep.all fun c => A.tag[c]! == 2) = true := hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    obtain ⟨⟨hp, _⟩, hk⟩ := hok
    refine ⟨?_, hA.irq, ?_⟩
    · cases ht : t.pend with
      | false => rfl
      | true => rw [hA.pend ht] at hp; exact Bool.noConfusion hp
    · intro k hk' hlt
      have h2 : A.tag[k]! = 2 := by simpa using List.all_eq_true.mp hk k hk'
      have hc := hA.cells k hlt
      unfold Abs.cellOk at hc
      rw [h2] at hc
      simpa using hc
  · have hf : ([] : List Summary).find? (·.applies A) = some U := hf
    simp at hf

theorem Summary.check_valid {rom : ByteArray} {U : Summary} {nodes : List Abs} {fuel : Nat}
    (h : U.check rom nodes fuel = true) : U.Valid rom := by
  simp only [Summary.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hE, h0⟩, hnode⟩, hc⟩ := h
  obtain ⟨N, hN, hsub⟩ := List.any_eq_true.mp hnode
  refine ⟨fun c t => (Summary.region rom U.keep U.exit.pc U.exit.sp).At nodes [U.exit] c t ∧ t.nmis = c.nmis, ?_⟩
  exact {
    enter := fun happ hA =>
      ⟨⟨N, Region.node_exp hc hN, .inl (Abs.sub_sound hsub (Summary.applies_holds hE h0 happ hA))⟩, rfl⟩
    step := fun {c t u} hin hs => by
      obtain ⟨hat, hn⟩ := hin
      obtain ⟨hp, hi, _⟩ := Summary.region_at hat
      rcases Region.At.step hc (fun U hU => nomatch hU) hat hs with ⟨B, hok, hlim, _⟩ | ⟨X, hX, hXh⟩ | hat'
      · have hok : (!B.pend && B.nmisMin == 0 && U.keep.all fun c => B.tag[c]! == 2) = true := hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
        have hlim : 0 < B.nmisMin := hlim
        omega
      · rw [List.mem_singleton.mp hX] at hXh
        exact .inr hXh
      · exact .inl ⟨hat', (hs.nmis_eq hp hi).trans hn⟩
    nmis := fun hin => hin.2
    keep := fun hin => (Summary.region_at hin.1).2.2 }

/-! ## Regions that hand over to one another -/

/-- A region with its nodes and exits. -/
abbrev Piece := Region × List Abs × List Abs

/-- The piece is a checked region of the system, and each of its exits is under a node of
some piece. -/
def Piece.Good (rom : ByteArray) (limit : Nat) (ok : Abs → Bool) (sums : List Summary) (sys : List Piece)
    (e : Piece) : Prop :=
  e.1.rom = rom ∧ e.1.limit = limit ∧ e.1.ok = ok ∧ e.1.sums = sums ∧
  (∃ fuel, e.1.check e.2.1 e.2.2 fuel = true) ∧
  ∀ X ∈ e.2.2, ∃ e' ∈ sys, ∃ N ∈ e'.2.1, X.sub N = true

theorem System.sound {rom : ByteArray} {limit : Nat} {ok : Abs → Bool} {sums : List Summary} {sys : List Piece}
    (hg : ∀ e ∈ sys, Piece.Good rom limit ok sums sys e) (hv : ∀ U ∈ sums, U.Valid rom)
    (P : Soft → Prop) (hP : ∀ A rr t, ok A = true → A.holds rr t → t.nmis ≤ limit → P t)
    (hK : ∀ U ∈ sums, ∀ c t, P c → (∀ k ∈ U.keep, k < 2048 → t.ram[k]! = c.ram[k]!) → P t)
    {rr s0 : Soft} (h0 : ∃ e ∈ sys, ∃ N ∈ e.2.1, N.holds rr s0) :
    ∀ t, Soft.Reach rom s0 t → t.nmis ≤ limit → P t := by
  intro t hreach hlim
  have inv := Soft.Reach.inv (rom := rom) (fun t => limit < t.nmis ∨ ∃ e ∈ sys, e.1.At e.2.1 e.2.2 rr t)
    (by
      intro t u hI hs
      rcases hI with hI | ⟨e, he, hat⟩
      · exact .inl (Nat.lt_of_lt_of_le hI hs.nmis_le)
      · obtain ⟨hrom, hlimit, hok, hsums, ⟨fuel, hc⟩, hex⟩ := hg e he
        rcases Region.At.step hc (by rw [hsums, hrom]; exact hv) hat (hrom ▸ hs) with ⟨B, _, hl, hB⟩ | ⟨X, hX, hXh⟩ | hat'
        · exact .inl (Nat.lt_of_lt_of_le (hlimit ▸ hl) hB.nmis)
        · obtain ⟨e', he', N, hN, hsub⟩ := hex X hX
          obtain ⟨_, _, _, _, ⟨fuel', hc'⟩, _⟩ := hg e' he'
          exact .inr ⟨e', he', N, Region.node_exp hc' hN, .inl (Abs.sub_sound hsub hXh)⟩
        · exact .inr ⟨e, he, hat'⟩)
    hreach
    (by
      obtain ⟨e, he, N, hN, hNh⟩ := h0
      obtain ⟨_, _, _, _, ⟨fuel, hc⟩, _⟩ := hg e he
      exact .inr ⟨e, he, N, Region.node_exp hc hN, .inl hNh⟩)
  rcases inv with h | ⟨e, he, A, hE, h⟩
  · omega
  · obtain ⟨hrom, hlimit, hok, hsums, _, _⟩ := hg e he
    have hokA : ok A = true := hok ▸ hE.1
    rcases h with hA | ⟨U, In, c, hf, hV, hAc, hin⟩
    · exact hP A rr t hokA hA hlim
    · have hU : U ∈ sums := hsums ▸ List.mem_of_find?_eq_some hf
      have hPc : P c := hP A rr c hokA hAc (by rw [← hV.nmis hin]; exact hlim)
      exact hK U hU c t hPc (hV.keep hin)

theorem Region.chain_sound {rom : ByteArray} {ok : Abs → Bool} {limit : Nat} {sums : List Summary}
    {stopOf : Abs → Abs → Bool} {search : Region → Abs → List Abs × List Abs} {fuel : Nat} :
    ∀ (n : Nat) (F : Abs), Region.chain rom ok limit sums stopOf search fuel n F = true →
      ∃ sys : List Piece, (∀ e ∈ sys, Piece.Good rom limit ok sums sys e) ∧
        ∃ e ∈ sys, ∃ N ∈ e.2.1, F.sub N = true := by
  intro n
  induction n with
  | zero => intro F h; exact absurd h (by simp [Region.chain])
  | succ n ih =>
    intro F h
    rw [Region.chain, Region.link, Bool.and_eq_true] at h
    obtain ⟨hF, h⟩ := h
    obtain ⟨N, hN, hsub⟩ := List.any_eq_true.mp hF
    split at h
    · exact ⟨[(({ rom, ok, stop := stopOf F, limit, sums } : Region), (search ({ rom, ok, stop := stopOf F, limit, sums } : Region) F).1, [])], fun e he => by
          rw [List.mem_singleton.mp he]
          exact ⟨rfl, rfl, rfl, rfl, ⟨fuel, h⟩, fun X hX => nomatch hX⟩,
        _, List.mem_singleton.mpr rfl, N, hN, hsub⟩
    · next e es _ =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hck, hrest⟩ := h
      obtain ⟨sys, hg, e', he', N', hN', hsub'⟩ := ih _ hrest
      refine ⟨(({ rom, ok, stop := stopOf F, limit, sums } : Region), (search ({ rom, ok, stop := stopOf F, limit, sums } : Region) F).1, [es.foldl Abs.join e]) :: sys, fun p hp => ?_, _, List.mem_cons_self, N, hN, hsub⟩
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]
        refine ⟨rfl, rfl, rfl, rfl, ⟨fuel, hck⟩, fun X hX => ?_⟩
        rw [List.mem_singleton.mp hX]
        exact ⟨e', List.mem_cons_of_mem _ he', N', hN', hsub'⟩
      · obtain ⟨a, b, c, d, e5, f⟩ := hg p hp
        exact ⟨a, b, c, d, e5, fun X hX =>
          let ⟨e', he', r⟩ := f X hX
          ⟨e', List.mem_cons_of_mem _ he', r⟩⟩

/-- **A chain that passes its checks covers every run.** If the chain of regions from `F`
passes, and every summary has passed its own check, then `P` (which follows from `ok`,
and is kept by whatever keeps the summaries' kept bytes) holds in every state the machine
reaches from a state of `F` within `limit` NMIs. -/
theorem Region.chain_reach {rom : ByteArray} {ok : Abs → Bool} {limit : Nat} {sums : List Summary}
    {stopOf : Abs → Abs → Bool} {search : Region → Abs → List Abs × List Abs} {fuel n : Nat} {F : Abs}
    (h : Region.chain rom ok limit sums stopOf search fuel n F = true) (hv : ∀ U ∈ sums, U.Valid rom)
    (P : Soft → Prop) (hP : ∀ A rr t, ok A = true → A.holds rr t → t.nmis ≤ limit → P t)
    (hK : ∀ U ∈ sums, ∀ c t, P c → (∀ k ∈ U.keep, k < 2048 → t.ram[k]! = c.ram[k]!) → P t)
    {rr s0 : Soft} (h0 : F.holds rr s0) :
    ∀ t, Soft.Reach rom s0 t → t.nmis ≤ limit → P t := by
  obtain ⟨sys, hg, e, he, N, hN, hsub⟩ := Region.chain_sound n F h
  exact System.sound hg hv P hP hK ⟨e, he, N, hN, Abs.sub_sound hsub h0⟩

end NES
