import NES.Proof.Soft
import NES.Proof.Step

/-! # A bare-machine run that reads no device is the timing-free machine's only run

Signatures of cartridge procedures are proved on the bare machine (`Bare`), which is a
function. The timing-free machine (`Soft`) is a relation: a device read may return
anything and an NMI may arrive. This file carries a bare run over. If the bare machine
runs `n` instructions without reading a controller port, and the timing-free machine
starts with the same registers and RAM in a state where no interrupt can arrive (`Calm`),
then the timing-free machine has no choice: every run of it goes through the same `n`
states.

"Reads no controller port" is stated without looking inside the run. Take a port whose
buttons are all held (`Loud`). A read of such a port leaves a nonzero byte in a shift
register, and nothing the bare machine can do afterwards clears both registers again
(`Marked`). So a run that starts and ends with the registers at zero has not read the
port. A signature that holds for every port and says "the port is as it was" therefore
gives a port-free run for free. -/

namespace NES

/-- Every button of both pads is held. -/
def Port.Loud (p : Port) : Prop := p.held1 = 0xFF ∧ p.held2 = 0xFF

/-- A pad's shift register holds something. -/
def Port.Marked (p : Port) : Prop := p.pad1.stateBuffer ≠ 0 ∨ p.pad2.stateBuffer ≠ 0

/-- All buttons held, nothing in the shift registers, no write on its way. -/
def Port.quiet : Port := { held1 := 0xFF, held2 := 0xFF }

theorem Port.quiet_loud : Port.quiet.Loud := ⟨rfl, rfl⟩
theorem Port.quiet_unmarked : ¬ Port.quiet.Marked := by
  intro h; rcases h with h | h <;> exact h rfl

theorem padStrobe_ne (v : UInt8) (pad : Controller) (h : pad.stateBuffer ≠ 0) :
    (ControlManager.padStrobe v 0xFF pad).stateBuffer ≠ 0 := by
  unfold ControlManager.padStrobe
  dsimp only
  split
  · exact (by decide : (0xFF : UInt8) ≠ 0)
  · exact h

theorem padRead_ne (pressed : UInt8) (pad : Controller) :
    (ControlManager.padRead pressed pad).2.stateBuffer ≠ 0 := by
  unfold ControlManager.padRead
  dsimp only
  intro h
  have : ∀ x : UInt8, x >>> 1 ||| 0x80 ≠ 0 := by intro x; bv_decide
  exact this _ h

theorem Port.strobe_loud (p : Port) (v : UInt8) (h : p.Loud) : (p.strobe v).Loud := h

theorem Port.strobe_marked (p : Port) (v : UInt8) (hl : p.Loud) (h : p.Marked) : (p.strobe v).Marked := by
  obtain ⟨h1, h2⟩ := hl
  unfold Port.strobe Port.Marked
  dsimp only
  rw [h1, h2]
  rcases h with h | h
  · exact Or.inl (padStrobe_ne v _ h)
  · exact Or.inr (padStrobe_ne v _ h)

theorem Port.tick_loud (p : Port) (h : p.Loud) : p.tick.Loud := by
  unfold Port.tick
  split
  · exact h
  · exact h
  · exact h

theorem Port.tick_marked (p : Port) (hl : p.Loud) (h : p.Marked) : p.tick.Marked := by
  unfold Port.tick
  split
  · exact h
  · exact h
  · exact Port.strobe_marked p _ hl h

theorem Port.read_loud (p : Port) (addr : UInt16) (bus : UInt8) (h : p.Loud) : (p.read addr bus).2.Loud := by
  unfold Port.read
  split <;> exact h

theorem Port.read_marked (p : Port) (addr : UInt16) (bus : UInt8) : (p.read addr bus).2.Marked := by
  unfold Port.read
  split
  · exact Or.inl (padRead_ne _ _)
  · exact Or.inr (padRead_ne _ _)

/-- What one read cycle of the bare machine is: of RAM or ROM, or of a port. -/
theorem Bare.read_cases (k : Cartridge) (addr : UInt16) (b : Bare) (v : UInt8) (b' : Bare)
    (h : b.read k addr = some (v, b')) :
    b'.regs = b.regs ∧ b'.ram = b.ram ∧ b'.port.Loud = b.port.tick.Loud ∧
    ((Soft.isMem addr = true ∧ v = busByte b.ram k addr ∧ b'.port = b.port.tick) ∨
      (Soft.isMem addr = false ∧ b'.port = (b.port.tick.read addr b.bus).2)) := by
  unfold Bare.read at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
      simpa [Soft.isMem] using hm
    · rename_i hm
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, rfl, ?_, Or.inr ⟨?_, rfl⟩⟩
        · unfold Port.read Port.Loud; split <;> rfl
        · simpa [Soft.isMem] using hm
      · cases h

theorem Bare.read_port (k : Cartridge) (addr : UInt16) (b : Bare) (v : UInt8) (b' : Bare)
    (h : b.read k addr = some (v, b')) (hl : b.port.Loud) :
    b'.port.Loud ∧ (b.port.Marked → b'.port.Marked) := by
  obtain ⟨_, _, hl', hc⟩ := Bare.read_cases k addr b v b' h
  refine ⟨by rw [hl']; exact Port.tick_loud _ hl, fun hm => ?_⟩
  rcases hc with ⟨_, _, hp⟩ | ⟨_, hp⟩
  · rw [hp]; exact Port.tick_marked _ hl hm
  · rw [hp]; exact Port.read_marked _ _ _

/-- What one write cycle of the bare machine is: to RAM, or to $4016. -/
theorem Bare.write_cases (addr : UInt16) (v : UInt8) (b b' : Bare) (h : b.write addr v = some b') :
    b'.regs = b.regs ∧
    ((addr < 0x2000 ∧ b'.ram = b.ram.set! (addr &&& 0x07FF).toNat v ∧ b'.port = b.port.tick) ∨
      (addr = 0x4016 ∧ b'.ram = b.ram ∧ b'.port = { b.port.tick with pending := some (v, false) })) := by
  unfold Bare.write at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, Or.inl ⟨hm, rfl, rfl⟩⟩
    · split at h
      · rename_i hm
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, Or.inr ⟨hm.1, rfl, rfl⟩⟩
      · cases h

theorem Bare.write_port (addr : UInt16) (v : UInt8) (b b' : Bare) (h : b.write addr v = some b')
    (hl : b.port.Loud) : b'.port.Loud ∧ (b.port.Marked → b'.port.Marked) := by
  obtain ⟨_, hc⟩ := Bare.write_cases addr v b b' h
  rcases hc with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
  · rw [hp]; exact ⟨Port.tick_loud _ hl, Port.tick_marked _ hl⟩
  · rw [hp]; exact ⟨Port.tick_loud _ hl, Port.tick_marked _ hl⟩

/-- A mark on the port outlasts any program. -/
theorem Prog.bare_port {α} (k : Cartridge) (p : Prog α) : ∀ (b : Bare) (a : α) (b' : Bare),
    p.bare k b = some (a, b') → b.port.Loud → b'.port.Loud ∧ (b.port.Marked → b'.port.Marked) := by
  induction p with
  | done a =>
    intro b a' b' h hl
    simp only [Prog.bare, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨hl, id⟩
  | getRegs f ih => intro b a b' h hl; exact ih _ _ _ _ h hl
  | setRegs r f ih => intro b a b' h hl; exact ih () { b with regs := r } a b' h hl
  | read addr f ih =>
    intro b a b' h hl
    simp only [Prog.bare] at h
    split at h
    · rename_i v b1 hr
      obtain ⟨hl1, hm1⟩ := Bare.read_port k addr b v b1 hr hl
      obtain ⟨hl2, hm2⟩ := ih _ _ _ _ h hl1
      exact ⟨hl2, fun hm => hm2 (hm1 hm)⟩
    · cases h
  | write addr v f ih =>
    intro b a b' h hl
    simp only [Prog.bare] at h
    split at h
    · rename_i b1 hw
      obtain ⟨hl1, hm1⟩ := Bare.write_port addr v b b1 hw hl
      obtain ⟨hl2, hm2⟩ := ih _ _ _ _ h hl1
      exact ⟨hl2, fun hm => hm2 (hm1 hm)⟩
    · cases h
  | cycle f ih => intro b a b' h; cases h
  | takeNmi f ih => intro b a b' h; cases h
  | quirk q f ih => intro b a b' h hl; exact ih _ _ _ _ h hl

theorem Bare.step_port (k : Cartridge) (b b' : Bare) (h : b.step k = some b') (hl : b.port.Loud) :
    b'.port.Loud ∧ (b.port.Marked → b'.port.Marked) := by
  obtain ⟨u, hu⟩ := Bare.step_eq k b b' h
  exact Prog.bare_port k _ b u b' hu hl

theorem Bare.steps_port (k : Cartridge) : ∀ (n : Nat) (b b' : Bare), Bare.steps k n b = some b' →
    b.port.Loud → b'.port.Loud ∧ (b.port.Marked → b'.port.Marked) := by
  intro n
  induction n with
  | zero =>
    intro b b' h hl
    simp only [Bare.steps, Option.some.injEq] at h
    subst h
    exact ⟨hl, id⟩
  | succ n ih =>
    intro b b' h hl
    obtain ⟨b1, h1, h2⟩ := Bare.steps_succ k n b b' h
    obtain ⟨hl1, hm1⟩ := Bare.step_port k b b1 h1 hl
    obtain ⟨hl2, hm2⟩ := ih b1 b' h2 hl1
    exact ⟨hl2, fun hm => hm2 (hm1 hm)⟩

namespace Soft

theorem isStatus_mem (addr : UInt16) (h : isMem addr = true) : isStatus addr = false := by
  simp only [isMem, isStatus] at *
  bv_decide

theorem look_mem (s : Soft) (addr : UInt16) (hm : isMem addr = true) (ha : s.armed = false)
    (hl : s.late = false) : s.look addr = s := by
  unfold look
  rw [isStatus_mem addr hm, ha]
  cases s
  simp_all

theorem poke_ram (s : Soft) (addr : UInt16) (v : UInt8) (hm : addr < 0x2000) (ha : s.armed = false)
    (hl : s.late = false) : s.poke addr v = { s with ram := s.ram.set! (addr &&& 0x07FF).toNat v } := by
  unfold poke
  rw [if_pos hm, ha, ← hl]

theorem poke_4016 (s : Soft) (v : UInt8) (ha : s.armed = false) (hl : s.late = false) :
    s.poke 0x4016 v = s := by
  unfold poke
  rw [if_neg (by decide), if_neg (by decide), ha]
  cases s
  simp_all

end Soft

/-- A program that runs on the bare machine and leaves a loud port unmarked has one run on
the timing-free machine: the same one. -/
theorem Prog.soft_follows {α} (k : Cartridge) (nmi : Bool → Prop) (p : Prog α) :
    ∀ (b : Bare) (a : α) (b' : Bare), p.bare k b = some (a, b') → b.port.Loud → ¬ b'.port.Marked →
    ∀ (s : Soft) (a2 : α) (s2 : Soft), s.regs = b.regs → s.ram = b.ram → s.armed = false → s.late = false →
    p.soft k.prgRom nmi s a2 s2 → a2 = a ∧ s2 = { s with regs := b'.regs, ram := b'.ram } := by
  induction p with
  | done a =>
    intro b a' b' h hl hm s a2 s2 hr hram ha hlate hs
    simp only [Prog.bare, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨rfl, ?_⟩
    rw [← hr, ← hram]
  | getRegs f ih =>
    intro b a b' h hl hm s a2 s2 hr hram ha hlate hs
    simp only [Prog.soft] at hs
    rw [hr] at hs
    exact ih _ _ _ _ h hl hm s a2 s2 hr hram ha hlate hs
  | setRegs r f ih =>
    intro b a b' h hl hm s a2 s2 hr hram ha hlate hs
    have := ih () { b with regs := r } a b' h hl hm { s with regs := r } a2 s2 rfl hram ha hlate hs
    exact this
  | read addr f ih =>
    intro b a b' h hl hm s a2 s2 hr hram ha hlate hs
    simp only [Prog.bare] at h
    split at h
    · rename_i v b1 hrd
      obtain ⟨hr1, hram1, _, hc⟩ := Bare.read_cases k addr b v b1 hrd
      obtain ⟨hl1, hm1⟩ := Bare.read_port k addr b v b1 hrd hl
      rcases hc with ⟨hmem, hv, _⟩ | ⟨_, hp⟩
      · simp only [Prog.soft, hmem, if_true] at hs
        rw [Soft.look_mem s addr hmem ha hlate] at hs
        have hpk : s.peek k.prgRom addr = v := by
          rw [hv]; unfold Soft.peek busByte; rw [hram]
        rw [hpk] at hs
        exact ih v b1 a b' h hl1 hm s a2 s2 (hr.trans hr1.symm) (hram.trans hram1.symm) ha hlate hs
      · exfalso
        have : b1.port.Marked := by rw [hp]; exact Port.read_marked _ _ _
        exact hm ((Prog.bare_port k _ b1 a b' h hl1).2 this)
    · cases h
  | write addr v f ih =>
    intro b a b' h hl hm s a2 s2 hr hram ha hlate hs
    simp only [Prog.bare] at h
    split at h
    · rename_i b1 hw
      obtain ⟨hr1, hc⟩ := Bare.write_cases addr v b b1 hw
      obtain ⟨hl1, _⟩ := Bare.write_port addr v b b1 hw hl
      simp only [Prog.soft] at hs
      rcases hc with ⟨hmem, hram1, _⟩ | ⟨rfl, hram1, _⟩
      · rw [Soft.poke_ram s addr v hmem ha hlate] at hs
        have := ih () b1 a b' h hl1 hm { s with ram := s.ram.set! (addr &&& 0x07FF).toNat v } a2 s2
          (hr.trans hr1.symm) (by rw [hram1, ← hram]) ha hlate hs
        exact this
      · rw [Soft.poke_4016 s v ha hlate] at hs
        exact ih () b1 a b' h hl1 hm s a2 s2 (hr.trans hr1.symm) (hram.trans hram1.symm) ha hlate hs
    · cases h
  | cycle f ih => intro b a b' h; cases h
  | takeNmi f ih => intro b a b' h; cases h
  | quirk q f ih =>
    intro b a b' h hl hm s a2 s2 hr hram ha hlate hs
    exact ih () b a b' h hl hm s a2 s2 hr hram ha hlate hs

/-- The bare machine runs an instruction only with the I flag set. -/
theorem Bare.step_I (k : Cartridge) (b b' : Bare) (h : b.step k = some b') :
    b.regs.ps &&& PSFlags.interrupt ≠ 0 := by
  intro hI
  have : Cpu.instr.bare k b = none := by
    unfold Cpu.instr Cpu.getOpCode Cpu.busRead
    simp [Prog.bare_bind, Prog.bare, Bare.read, hI, Cpu.getRegs]
  unfold Bare.step at h
  rw [this] at h
  cases h

/-- No interrupt can arrive: NMIs are off and have been for an instruction, and the I flag
was set through the last instruction. -/
structure Soft.Calm (s : Soft) : Prop where
  pend : s.pend = false
  irqOk : s.irqOk = false
  hot : s.hot = 0
  nmiOn : s.nmiOn = false
  armed : s.armed = false
  late : s.late = false

/-- The timing-free machine `n` instructions on, with the bare machine's registers and
RAM. -/
def Soft.after (s : Soft) (n : Nat) (b : Bare) : Soft :=
  { s with regs := b.regs, ram := b.ram, age := s.age + n }

theorem Soft.after_calm (s : Soft) (n : Nat) (b : Bare) (h : s.Calm) : (s.after n b).Calm :=
  ⟨h.pend, h.irqOk, h.hot, h.nmiOn, h.armed, h.late⟩

theorem Soft.after_zero (s : Soft) (b : Bare) (hr : s.regs = b.regs) (hram : s.ram = b.ram) :
    s.after 0 b = s := by
  cases s
  simp_all [Soft.after]

theorem Soft.after_after (s : Soft) (m n : Nat) (b b' : Bare) :
    (s.after m b).after n b' = s.after (m + n) b' := by
  simp [Soft.after, Nat.add_assoc]

/-- One instruction of the bare machine is the timing-free machine's only step. -/
theorem Soft.Step.follow (k : Cartridge) (b b' : Bare) (h : b.step k = some b') (hl : b.port.Loud)
    (hm : ¬ b'.port.Marked) (hI' : b'.regs.ps &&& PSFlags.interrupt ≠ 0)
    (s u : Soft) (hr : s.regs = b.regs) (hram : s.ram = b.ram) (hc : s.Calm)
    (hs : Soft.Step k.prgRom s u) : u = s.after 1 b' := by
  have hI := Bare.step_I k b b' h
  obtain ⟨un, hb⟩ := Bare.step_eq k b b' h
  cases hs with
  | instr hi =>
    rename_i s1
    obtain ⟨_, rfl⟩ := Prog.soft_follows k _ Cpu.instr b un b' hb hl hm s () s1 hr hram hc.armed hc.late hi
    have h1 : s.iClear = false := by
      unfold Soft.iClear; rw [hr]; simpa using hI
    have h2 : ({ s with regs := b'.regs, ram := b'.ram } : Soft).iClear = false := by
      unfold Soft.iClear; simpa using hI'
    unfold Soft.tick Soft.after
    rw [h1, h2]
    simp [hc.late, hc.hot, hc.nmiOn, hc.pend, hc.irqOk]
  | nmi hp _ => rw [hc.pend] at hp; cases hp
  | irq hq _ => rw [hc.irqOk] at hq; cases hq

/-- A run of the timing-free machine either stops at its start or begins with a step. -/
theorem Soft.Reach.head {rom : ByteArray} {s u : Soft} (h : Soft.Reach rom s u) :
    u = s ∨ ∃ t, Soft.Step rom s t ∧ Soft.Reach rom t u := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hst ih =>
    rcases ih with rfl | ⟨t, h1, h2⟩
    · exact Or.inr ⟨_, hst, Soft.Reach.refl _⟩
    · exact Or.inr ⟨t, h1, Soft.Reach.step h2 hst⟩

/-- The timing-free machine follows a bare run that reads no port. Every state it can
reach from `s` is one of the bare run's first `n` states, or lies beyond the last. -/
theorem Soft.Reach.follow (k : Cartridge) : ∀ (n : Nat) (b b' : Bare), Bare.steps k n b = some b' →
    b.port.Loud → ¬ b'.port.Marked → b'.regs.ps &&& PSFlags.interrupt ≠ 0 →
    ∀ (s u : Soft), s.regs = b.regs → s.ram = b.ram → s.Calm → Soft.Reach k.prgRom s u →
    (∃ j bj, j < n ∧ Bare.steps k j b = some bj ∧ u = s.after j bj) ∨ Soft.Reach k.prgRom (s.after n b') u := by
  intro n
  induction n with
  | zero =>
    intro b b' h hl hm hI' s u hr hram hc hu
    simp only [Bare.steps, Option.some.injEq] at h
    subst h
    right
    rw [Soft.after_zero s b hr hram]; exact hu
  | succ n ih =>
    intro b b' h hl hm hI' s u hr hram hc hu
    obtain ⟨b1, h1, h2⟩ := Bare.steps_succ k n b b' h
    have hs0 : s.after 0 b = s := Soft.after_zero s b hr hram
    rcases hu.head with rfl | ⟨t, hst, htu⟩
    · exact Or.inl ⟨0, b, Nat.succ_pos _, rfl, hs0.symm⟩
    · obtain ⟨hl1, hm1⟩ := Bare.step_port k b b1 h1 hl
      have hm1' : ¬ b1.port.Marked := fun hx => hm ((Bare.steps_port k n b1 b' h2 hl1).2 hx)
      have hI1 : b1.regs.ps &&& PSFlags.interrupt ≠ 0 := by
        cases n with
        | zero => simp only [Bare.steps, Option.some.injEq] at h2; subst h2; exact hI'
        | succ m =>
          obtain ⟨b2, h3, _⟩ := Bare.steps_succ k m b1 b' h2
          exact Bare.step_I k b1 b2 h3
      have ht := Soft.Step.follow k b b1 h1 hl hm1' hI1 s t hr hram hc hst
      subst ht
      rcases ih b1 b' h2 hl1 hm hI' (s.after 1 b1) u rfl rfl (Soft.after_calm s 1 b1 hc) htu with
        ⟨j, bj, hj, hbj, rfl⟩ | hreach
      · refine Or.inl ⟨j + 1, bj, Nat.succ_lt_succ hj, ?_, ?_⟩
        · rw [Bare.steps_succ_eq, h1]; exact hbj
        · rw [Soft.after_after, Nat.add_comm]
      · right
        rw [Soft.after_after, Nat.add_comm] at hreach
        exact hreach

end NES
