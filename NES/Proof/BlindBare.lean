import NES.Proof.BlindFrame
import NES.Proof.Trail
open Std.Do

/-! # From two bare-machine runs to two consoles

The instructions that handle the buttons are proved on the bare machine, as procedure
signatures. `Blind.stretch` carries such a proof over to consoles: if a console is quiet
(nothing can interrupt the program), and the bare runs of the two consoles end in states
that agree where they should, then the consoles are related again afterwards, and the
frame has not ended in between. -/

namespace NES

/-- The bare machine a console looks like when no write to $4016 is on its way. -/
def Console.bare (s : Console) : Bare :=
  { regs := s.regs, ram := s.ram, bus := s.bus
    port := { pad1 := s.held.shift1, pad2 := s.held.shift2, held1 := s.held.pad1, held2 := s.held.pad2
              lastWrite := s.hw.ctl.writeValue }
    hw := s.hw.trail }

instance (c : Cpu) : Decidable c.noDma := by unfold Cpu.noDma; exact inferInstance

/-- Nothing can disturb a program on this console, and the buttons are settled: what is
held is what was last sampled. -/
def Console.quiet (k : Cartridge) (s : Console) : Bool :=
  decide (s.hw.cart.prgRom = k.prgRom) && decide s.hw.cpu.noDma && s.hw.apu.dmc.bytesRemaining == 0 &&
  !s.hw.ppu.control.nmiOnVerticalBlank && s.hw.ctl.writePending == 0 &&
  s.held.pad1 == s.held.next.pad1 && s.held.pad2 == s.held.next.pad2 &&
  s.held.polls == s.hw.ctl.pollCounter &&
  s.held.resetPressed == s.held.next.reset && s.held.powerPressed == s.held.next.power

theorem Console.quiet_iff (k : Cartridge) (s : Console) : s.quiet k = true ↔
    (s.hw.cart.prgRom = k.prgRom ∧ s.hw.cpu.noDma ∧ s.hw.apu.dmc.bytesRemaining = 0 ∧
     s.hw.ppu.control.nmiOnVerticalBlank = false ∧ s.hw.ctl.writePending = 0 ∧
     s.held.pad1 = s.held.next.pad1 ∧ s.held.pad2 = s.held.next.pad2 ∧
     s.held.polls = s.hw.ctl.pollCounter ∧
     s.held.resetPressed = s.held.next.reset ∧ s.held.powerPressed = s.held.next.power) := by
  simp [Console.quiet, and_assoc]

theorem Console.sees_bare (k : Cartridge) (s : Console) (h : s.quiet k = true) : (SeesHw s.hw.cart s.bare s).down := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := (Console.quiet_iff k s).mp h
  refine ⟨⟨rfl, rfl, rfl, h2, h3, h4, rfl, rfl, h6.symm, rfl, h7.symm, rfl, rfl, ?_⟩, rfl⟩
  show s.hw.ctl.view = _
  simp only [ControlManager.view, h5]
  rfl

theorem Cpu.execs_sees (k : Cartridge) (n : Nat) (b b' : Bare) (h : Bare.steps k n b = some b')
    (s : Console) (hs : (SeesHw k b s).down) : (SeesHw k b' (Cpu.execs n s).2).down := by
  have w := Cpu.execs_bare k n b b' h s hs
  simp [wp, StateT.run, Id.run] at w
  exact w

/-! ## Two things every instruction keeps -/

/-- The buttons given for the next sample, and the reset and power buttons, are as in `N`. -/
def Held.Keeps (N : Input) (h : Held) : Prop :=
  h.next = N ∧ h.resetPressed = N.reset ∧ h.powerPressed = N.power

theorem Bus.run_keeps {α} (N : Input) (p : Bus α) : ∀ s : Console, s.held.Keeps N → (p.run s).2.held.Keeps N := by
  induction p with
  | done a => intro s h; exact h
  | hw m k ih =>
    intro s h
    simp only [Bus.run, CM.bind_apply]
    exact ih _ _ (by rw [liftHw_apply]; exact h)
  | ramGet i k ih => intro s h; exact ih _ _ h
  | ramSet i v k ih => intro s h; exact ih _ _ (by cases s; exact h)
  | portRead a k ih =>
    intro s h
    simp only [Bus.run, CM.bind_apply]
    refine ih _ _ ?_
    cases s with | mk hw r b m held =>
    show Held.Keeps N (ControlManager.readPort a b held).2
    simp only [ControlManager.readPort]
    split <;> exact h
  | sample k ih =>
    intro s h
    simp only [Bus.run, CM.bind_apply]
    refine ih _ _ ?_
    cases s with | mk hw r b m held =>
    show Held.Keeps N (if _ then _ else _ : Console).held
    split
    · exact ⟨h.1, by rw [← h.1], by rw [← h.1]⟩
    · exact h
  | writes k ih =>
    intro s h
    simp only [Bus.run, CM.bind_apply]
    refine ih _ _ ?_
    cases s with | mk hw r b m held =>
    show Held.Keeps N (ControlManager.strobePads _ held)
    simp only [ControlManager.strobePads]
    split <;> exact h
  | getBus k ih => intro s h; exact ih _ _ h
  | latch v k ih => intro s h; exact ih _ _ (by cases s; exact h)
  | getRegs k ih => intro s h; exact ih _ _ h
  | setRegs r k ih => intro s h; exact ih _ _ (by cases s; exact h)

theorem Cpu.execs_keeps (N : Input) : ∀ (n : Nat) (s : Console), s.held.Keeps N → (Cpu.execs n s).2.held.Keeps N
  | 0, _, h => h
  | n + 1, s, h => by
    rw [Cpu.execs_succ]
    refine Cpu.execs_keeps N n _ ?_
    rw [← Cpu.execB_run]
    exact Bus.run_keeps N _ s h

/-- The sample count the pads have caught up with is the hardware's. -/
def Console.Polled (s : Console) : Prop := s.held.polls = s.hw.ctl.pollCounter

theorem Cpu.sampleHeld_polled (s : Console) : (Cpu.sampleHeld s).2.Polled := by
  cases s with | mk hw r b m held =>
  show Console.Polled (if _ then _ else _)
  split
  · rfl
  · rename_i h
    have : hw.ctl.pollCounter = held.polls := by simpa using h
    exact this.symm

theorem Cpu.memoryRead_polled (addr : UInt16) (s : Console) : (Cpu.memoryRead addr s).2.Polled := by
  simp only [Cpu.memoryRead, Cpu.endCpuCycle, CM.bind_apply, CM.pure_apply]
  exact Cpu.sampleHeld_polled _

theorem Cpu.memoryWrite_polled (addr : UInt16) (v : UInt8) (s : Console) : (Cpu.memoryWrite addr v s).2.Polled := by
  simp only [Cpu.memoryWrite, Cpu.endCpuCycle, CM.bind_apply]
  exact Cpu.sampleHeld_polled _

theorem Console.Polled.modCpu {s : Console} (h : s.Polled) (g : Cpu → Cpu) : (liftHw (modCpu g) s).2.Polled := by
  rw [liftHw_apply, modCpu_apply]; exact h

theorem Prog.run_polled {α} (p : Prog α) : ∀ s : Console, s.Polled → (p.run s).2.Polled := by
  induction p with
  | done a => intro s h; exact h
  | getRegs k ih => intro s h; exact ih _ _ h
  | setRegs r k ih => intro s h; exact ih _ _ (by cases s; exact h)
  | read addr k ih => intro s _; exact ih _ _ (Cpu.memoryRead_polled addr s)
  | write addr v k ih => intro s _; exact ih _ _ (Cpu.memoryWrite_polled addr v s)
  | cycle k ih =>
    intro s h
    simp only [Prog.run, CM.bind_apply]
    exact ih _ _ (by rw [liftHw_apply]; exact h)
  | takeNmi k ih =>
    intro s h
    simp only [Prog.run, CM.bind_apply]
    refine ih _ _ ?_
    rw [liftHw_apply]
    show _ = (Cpu.pollNmi s.hw).2.ctl.pollCounter
    have : (Cpu.pollNmi s.hw).2.ctl = s.hw.ctl := by
      have hb : ∀ {α β} (a : M α) (f : α → M β) (h : Hw), (a >>= f) h = f (a h).1 (a h).2 := fun _ _ _ => rfl
      cases e : s.hw.cpu.needNmi
      · simp only [Cpu.pollNmi, hb, getCpu_apply, e]; rfl
      · simp only [Cpu.pollNmi, hb, getCpu_apply, e, modCpu_apply]; rfl
    rw [this]; exact h
  | quirk q k ih =>
    intro s h
    cases q <;> simp only [Prog.run, CM.bind_apply] <;> exact ih _ _ (h.modCpu _)

set_option maxRecDepth 100000 in
theorem Cpu.exec_polled (s : Console) (h : s.Polled) : (Cpu.exec s).2.Polled := by
  simp only [Cpu.exec, CM.bind_apply]
  have h1 := Prog.run_polled Cpu.instr s h
  have e0 : ∀ h : Hw, (Cpu.interruptDue h).2 = h := by
    intro h; simp [Cpu.interruptDue, bind, StateT.bind, getCpu_apply, pure, StateT.pure]
  have e : ∀ x : Console, liftHw Cpu.interruptDue x = ((Cpu.interruptDue x.hw).1, x) := by
    intro x; rw [liftHw_apply, e0]
  rw [e]
  split
  · exact Prog.run_polled Cpu.irq _ h1
  · exact h1

theorem Cpu.execs_polled : ∀ (n : Nat) (s : Console), s.Polled → (Cpu.execs n s).2.Polled
  | 0, _, h => h
  | n + 1, s, h => by rw [Cpu.execs_succ]; exact Cpu.execs_polled n _ (Cpu.exec_polled s h)

/-! ## The bridge -/

variable {ok : UInt8 → Prop} {okRam : Nat → UInt8 → Prop} {p0 : UInt32} {T : List Nat} {s s' : Console}

/-- A console related to a quiet one is quiet, once the buttons have been sampled. -/
theorem Blind.quiet (hb : Blind ok okRam p0 T s s') (k : Cartridge) (hq : s.quiet k = true)
    (hp : s.held.polls ≠ p0) : s'.quiet k = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (Console.quiet_iff k s).mp hq
  rw [Console.quiet_iff, hb.hw]
  exact ⟨h1, h2, h3, h4, h5, hb.steady hp, by rw [hb.pad2, hb.next2]; exact h7, by rw [hb.polls]; exact h8,
    by rw [hb.reset, hb.nextReset]; exact h9, by rw [hb.power, hb.nextPower]; exact h10⟩

theorem Blind.stretch (k : Cartridge) {T' : List Nat} {n : Nat} {bn bn' : Bare} {W : List Tick}
    (hb : Blind ok okRam p0 T s s') (hq : s.quiet k = true) (hp : s.held.polls ≠ p0)
    (hn : Bare.steps k n s.bare = some bn) (hn' : Bare.steps k n s'.bare = some bn')
    (hW : bn.hw = s.bare.hw.run W) (hW' : bn'.hw = s'.bare.hw.run W)
    (hf : s.hw.sameFrame s.hw.ppu.frameCount W = true)
    (hregs : bn'.regs = bn.regs) (hbus : bn'.bus = bn.bus) (hsize : bn'.ram.size = bn.ram.size)
    (hram : ∀ i, i ∉ T' → bn'.ram[i]! = bn.ram[i]!) (hramT : ∀ i, i ∈ T' → okRam i bn'.ram[i]!)
    (hpend : bn.port.pending = none) (hpend' : bn'.port.pending = none)
    (hp1 : bn'.port.pad1 = bn.port.pad1) (hp2 : bn'.port.pad2 = bn.port.pad2)
    (hh1 : ok bn'.port.held1) (hh2 : bn'.port.held2 = bn.port.held2) :
    Blind ok okRam p0 T' (Cpu.execs n s).2 (Cpu.execs n s').2 ∧
    ∀ j, j < n → (Cpu.execs j s).2.hw.ppu.frameCount = s.hw.ppu.frameCount ∧
      (Cpu.execs j s').2.hw.ppu.frameCount = s.hw.ppu.frameCount := by
  have hq' := hb.quiet k hq hp
  have hs := Console.sees_bare k s hq
  have hs' := Console.sees_bare k s' hq'
  have ehw : s'.bare.hw = s.bare.hw := by simp only [Console.bare, hb.hw]
  have hk : k.prgRom = s.hw.cart.prgRom := ((Console.quiet_iff k s).mp hq).1.symm
  have hk' : k.prgRom = s'.hw.cart.prgRom := ((Console.quiet_iff k s').mp hq').1.symm
  have cg := fun j b => Bare.steps_congr k s.hw.cart hk j b
  have cg' := fun j b => Bare.steps_congr k s'.hw.cart hk' j b
  rw [cg] at hn
  rw [cg'] at hn'
  constructor
  · obtain ⟨⟨a1, _, a3, _, _, _, a7, a8⟩, a9⟩ := Cpu.execs_sees _ n _ bn hn s hs
    obtain ⟨⟨c1, _, c3, _, _, _, c7, c8⟩, c9⟩ := Cpu.execs_sees _ n _ bn' hn' s' hs'
    simp only [PortOk, hpend] at a8
    simp only [PortOk, hpend'] at c8
    obtain ⟨_, _, _, h5, h6, _, h7, h8, h9, h10⟩ := (Console.quiet_iff k s).mp hq
    obtain ⟨_, _, _, h5', h6', _, h7', h8', h9', h10'⟩ := (Console.quiet_iff k s').mp hq'
    have kp := Cpu.execs_keeps s.held.next n s ⟨rfl, h9, h10⟩
    have kp' := Cpu.execs_keeps s'.held.next n s' ⟨rfl, h9', h10'⟩
    have pl : (Cpu.execs n s).2.Polled := Cpu.execs_polled n s h8
    have pl' : (Cpu.execs n s').2.Polled := Cpu.execs_polled n s' h8'
    have ehw' : (Cpu.execs n s').2.hw = (Cpu.execs n s).2.hw := by rw [a9, c9, hW, hW', ehw]
    exact {
      hw := ehw'
      regs := by rw [a3, c3, hregs]
      bus := by rw [a7, c7, hbus]
      size := by rw [a1, c1, hsize]
      ram := fun i hi => by rw [a1, c1]; exact hram i hi
      ramT := fun i hi => by rw [c1]; exact hramT i hi
      shift1 := by rw [a8.2.2.2.2.1, c8.2.2.2.2.1, hp1]
      shift2 := by rw [a8.2.2.2.2.2.1, c8.2.2.2.2.2.1, hp2]
      polls := by rw [pl, pl', ehw']
      pad2 := by rw [a8.2.2.1, c8.2.2.1, hh2]
      next2 := by rw [a8.2.2.2.1, c8.2.2.2.1, hh2]
      nextReset := by rw [kp.1, kp'.1]; exact hb.nextReset
      nextPower := by rw [kp.1, kp'.1]; exact hb.nextPower
      reset := by rw [kp.2.1, kp'.2.1]; exact hb.nextReset
      power := by rw [kp.2.2, kp'.2.2]; exact hb.nextPower
      ok1 := by rw [c8.1]; exact hh1
      okNext := by rw [c8.2.1]; exact hh1
      steady := fun _ => by rw [c8.1, c8.2.1] }
  · intro j hj
    have hf' : s.bare.hw.val.sameFrame s.hw.ppu.frameCount W = true := hf
    constructor
    · obtain ⟨bj, e1, e2⟩ := Bare.steps_sameFrame _ n j _ bn W _ (Nat.le_of_lt hj) hn hW hf'
      rw [(Cpu.execs_sees _ j _ bj e1 s hs).2]; exact e2
    · obtain ⟨bj, e1, e2⟩ := Bare.steps_sameFrame _ n j _ bn' W _ (Nat.le_of_lt hj) hn' hW' (by rw [ehw]; exact hf')
      rw [(Cpu.execs_sees _ j _ bj e1 s' hs').2]; exact e2

end NES
