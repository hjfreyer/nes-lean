import NES.Refine

/-! # Where a stretch of bare-machine code can be, cycle by cycle

A signature that says "this code leaves the hardware at `hw.run l`" fixes the list of bus
cycles the code goes through. After each of its instructions the hardware is therefore
`hw.run p` for a prefix `p` of `l`, whatever the data. So a property of the hardware that
holds after every prefix of `l` holds between any two instructions of the code. -/

namespace NES

/-- `t'` is `t` after some more bus cycles. -/
def Trail.Ext (t t' : Trail) : Prop := t'.start = t.start ∧ ∃ l, t'.ticks = l ++ t.ticks

theorem Trail.Ext.refl (t : Trail) : t.Ext t := ⟨rfl, [], rfl⟩

theorem Trail.Ext.trans {a b c : Trail} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c := by
  obtain ⟨e1, l1, f1⟩ := h1
  obtain ⟨e2, l2, f2⟩ := h2
  exact ⟨e2.trans e1, l2 ++ l1, by rw [f2, f1, List.append_assoc]⟩

theorem Trail.Ext.tick (t : Trail) (x : Tick) : t.Ext (t.tick x) := ⟨rfl, [x], rfl⟩

/-- Between the start and the end of `t.run W`, the hardware is `t.run p` for a prefix `p`
of `W`. -/
theorem Trail.Ext.prefix {t tj : Trail} {W : List Tick} (h1 : t.Ext tj) (h2 : tj.Ext (t.run W)) :
    ∃ p, p <+: W ∧ tj.val = t.val.run p := by
  obtain ⟨e1, l1, f1⟩ := h1
  obtain ⟨_, l2, f2⟩ := h2
  rw [Trail.run_ticks, f1, ← List.append_assoc] at f2
  have hW : W.reverse = l2 ++ l1 := List.append_cancel_right f2
  have hW' : W = l1.reverse ++ l2.reverse := by
    rw [← List.reverse_append, ← hW, List.reverse_reverse]
  refine ⟨l1.reverse, ⟨l2.reverse, hW'.symm⟩, ?_⟩
  have : tj = t.run l1.reverse := by
    cases tj with | mk st tk =>
    have a := Trail.run_ticks t l1.reverse
    have b := Trail.run_start t l1.reverse
    cases hr : t.run l1.reverse with | mk st' tk' =>
    rw [hr] at a b
    simp only [List.reverse_reverse] at a
    simp only at e1 f1 a b
    rw [e1, f1, a, b]
  rw [this, Trail.val_run]

theorem Bare.read_ext (k : Cartridge) (addr : UInt16) (b : Bare) (v : UInt8) (b' : Bare)
    (h : b.read k addr = some (v, b')) : b.hw.Ext b'.hw := by
  unfold Bare.read at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact Trail.Ext.tick _ _
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact Trail.Ext.tick _ _
      · cases h

theorem Bare.write_ext (addr : UInt16) (v : UInt8) (b b' : Bare)
    (h : b.write addr v = some b') : b.hw.Ext b'.hw := by
  unfold Bare.write at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact Trail.Ext.tick _ _
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact Trail.Ext.tick _ _
      · cases h

theorem Prog.bare_ext {α} (k : Cartridge) (p : Prog α) : ∀ (b : Bare) (a : α) (b' : Bare),
    p.bare k b = some (a, b') → b.hw.Ext b'.hw := by
  induction p with
  | done a =>
    intro b a' b' h
    simp only [Prog.bare, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact Trail.Ext.refl _
  | getRegs f ih => intro b a b' h; exact ih _ _ _ _ h
  | setRegs r f ih => intro b a b' h; exact ih () { b with regs := r } a b' h
  | read addr f ih =>
    intro b a b' h
    simp only [Prog.bare] at h
    split at h
    · rename_i v b1 hr
      exact (Bare.read_ext k addr b v b1 hr).trans (ih _ _ _ _ h)
    · cases h
  | write addr v f ih =>
    intro b a b' h
    simp only [Prog.bare] at h
    split at h
    · rename_i b1 hw
      exact (Bare.write_ext addr v b b1 hw).trans (ih _ _ _ _ h)
    · cases h
  | cycle f ih => intro b a b' h; cases h
  | takeNmi f ih => intro b a b' h; exact ih _ _ _ _ h
  | quirk q f ih => intro b a b' h; exact ih _ _ _ _ h

theorem Bare.step_ext (k : Cartridge) (b b' : Bare) (h : b.step k = some b') : b.hw.Ext b'.hw := by
  obtain ⟨u, hi⟩ := Bare.step_eq k b b' h
  exact Prog.bare_ext k _ _ _ _ hi

theorem Bare.steps_ext (k : Cartridge) : ∀ (n : Nat) (b b' : Bare), Bare.steps k n b = some b' → b.hw.Ext b'.hw
  | 0, b, b', h => by
    simp only [Bare.steps, Option.some.injEq] at h
    subst h
    exact Trail.Ext.refl _
  | n + 1, b, b', h => by
    obtain ⟨b1, h1, h2⟩ := Bare.steps_succ k n b b' h
    exact (Bare.step_ext k b b1 h1).trans (Bare.steps_ext k n b1 b' h2)

/-- A run of `n` instructions has a state after each `j ≤ n` of them, on the way. -/
theorem Bare.steps_mid (k : Cartridge) : ∀ (n j : Nat) (b b' : Bare), j ≤ n → Bare.steps k n b = some b' →
    ∃ bj, Bare.steps k j b = some bj ∧ Bare.steps k (n - j) bj = some b'
  | n, 0, b, b', _, h => ⟨b, rfl, h⟩
  | 0, j + 1, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | n + 1, j + 1, b, b', hj, h => by
    obtain ⟨b1, h1, h2⟩ := Bare.steps_succ k n b b' h
    obtain ⟨bj, e1, e2⟩ := Bare.steps_mid k n j b1 b' (Nat.le_of_succ_le_succ hj) h2
    refine ⟨bj, ?_, ?_⟩
    · simp only [Bare.steps, h1, Option.bind_some]; exact e1
    · rw [Nat.succ_sub_succ]; exact e2

/-! The bare machine looks at the cartridge only through its program ROM. -/

theorem busByte_congr (r : ByteArray) (k k' : Cartridge) (h : k.prgRom = k'.prgRom) (addr : UInt16) :
    busByte r k addr = busByte r k' addr := by
  simp only [busByte, h]

theorem Bare.read_congr (k k' : Cartridge) (h : k.prgRom = k'.prgRom) (addr : UInt16) (b : Bare) :
    b.read k addr = b.read k' addr := by
  simp only [Bare.read, busByte_congr b.ram k k' h]

theorem Prog.bare_congr {α} (k k' : Cartridge) (h : k.prgRom = k'.prgRom) (p : Prog α) :
    ∀ b : Bare, p.bare k b = p.bare k' b := by
  induction p with
  | done a => intro b; rfl
  | getRegs f ih => intro b; exact ih _ _
  | setRegs r f ih => intro b; exact ih _ _
  | read addr f ih =>
    intro b
    simp only [Prog.bare, Bare.read_congr k k' h, ih]
  | write addr v f ih =>
    intro b
    simp only [Prog.bare, ih]
  | cycle f ih => intro b; rfl
  | takeNmi f ih => intro b; exact ih _ _
  | quirk q f ih => intro b; exact ih _ _

theorem Bare.steps_congr (k k' : Cartridge) (h : k.prgRom = k'.prgRom) : ∀ (n : Nat) (b : Bare),
    Bare.steps k n b = Bare.steps k' n b
  | 0, _ => rfl
  | n + 1, b => by
    have e : Bare.steps k n = Bare.steps k' n := funext (Bare.steps_congr k k' h n)
    simp only [Bare.steps, Bare.step, Prog.bare_congr k k' h, e]

/-- The frame does not end during any of these bus cycles. -/
def Hw.sameFrame (h : Hw) (frame : UInt32) : List Tick → Bool
  | [] => h.ppu.frameCount == frame
  | x :: l => h.ppu.frameCount == frame && (h.tick x).sameFrame frame l

theorem Hw.sameFrame_prefix (frame : UInt32) : ∀ (W : List Tick) (h : Hw) (p : List Tick),
    h.sameFrame frame W = true → p <+: W → (h.run p).ppu.frameCount = frame
  | [], h, p, hc, hp => by
    rw [List.prefix_nil.mp hp]
    simpa [Hw.sameFrame, Hw.run] using hc
  | x :: W, h, [], hc, _ => by
    simp only [Hw.sameFrame, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  | x :: W, h, y :: p, hc, hp => by
    simp only [Hw.sameFrame, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
    exact Hw.sameFrame_prefix frame W (h.tick y) p hc.2 hp'

/-- If a stretch of `n` instructions leaves the hardware at `hw.run W`, and the frame does
not end during the cycles `W`, then it has not ended after any `j ≤ n` of the
instructions. -/
theorem Bare.steps_sameFrame (k : Cartridge) (n j : Nat) (b b' : Bare) (W : List Tick) (frame : UInt32)
    (hj : j ≤ n) (h : Bare.steps k n b = some b') (hW : b'.hw = b.hw.run W)
    (hf : b.hw.val.sameFrame frame W = true) :
    ∃ bj, Bare.steps k j b = some bj ∧ bj.hw.val.ppu.frameCount = frame := by
  obtain ⟨bj, e1, e2⟩ := Bare.steps_mid k n j b b' hj h
  have x1 := Bare.steps_ext k j b bj e1
  have x2 := Bare.steps_ext k (n - j) bj b' e2
  rw [hW] at x2
  obtain ⟨p, hp, hv⟩ := Trail.Ext.prefix x1 x2
  exact ⟨bj, e1, by rw [hv]; exact Hw.sameFrame_prefix frame W _ p hf hp⟩

end NES
