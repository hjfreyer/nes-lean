import NES.Proof.Core
import NES.Proof.Soft

/-!
# The console's runs are runs of the timing-free machine

`Con rom n r ram c` says what the timing-free machine knows about the console `c`: the
program ROM, the registers, the RAM, and whether the last write to the PPU's control
register asked for NMIs. Every bus cycle of the CPU keeps it, sprite and sample DMA
included, so a program run on the console (`Prog.run`) is one of the runs `Prog.soft`
allows.
-/

open Std.Do

namespace NES

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-- What the timing-free machine knows about the console. -/
abbrev Con (rom : ByteArray) (n : Bool) (r : Regs) (ram : ByteArray) (c : Console) : Prop :=
  c.hw.cart.prgRom = rom ∧ c.hw.ppu.control.nmiOnVerticalBlank = n ∧
    c.hw.ppu.allowFullPpuAccess = true ∧ c.regs = r ∧ c.ram = ram

abbrev ConA (rom : ByteArray) (n : Bool) (r : Regs) (ram : ByteArray) : Assertion (.arg Console .pure) :=
  fun c => ⌜Con rom n r ram c⌝

/-- The hardware's own steps do not touch the registers or RAM. -/
theorem liftHw_con {α} (rom n n' r ram) (f : M α) (h : ⦃HwCore rom n⦄ f ⦃⇓ _ => HwCore rom n'⦄) :
    ⦃ConA rom n r ram⦄ liftHw f ⦃⇓ _ => ConA rom n' r ram⦄ := by
  intro s hs
  have := h s.hw (by simp_all)
  simp_all [Con, liftHw_apply, wp, StateT.run, Id.run]

theorem liftHw_con_val {α} (rom n r ram) (P : α → Prop) (f : M α)
    (h : ⦃HwCore rom n⦄ f ⦃⇓ a s => ⌜s.cart.prgRom = rom ∧ s.ppu.control.nmiOnVerticalBlank = n ∧
      s.ppu.allowFullPpuAccess = true ∧ P a⌝⦄) :
    ⦃ConA rom n r ram⦄ liftHw f ⦃⇓ a c => ⌜Con rom n r ram c ∧ P a⌝⦄ := by
  intro s hs
  have := h s.hw (by simp_all)
  simp_all [Con, liftHw_apply, wp, StateT.run, Id.run]

theorem latchBus_con (rom n r ram) (x : UInt8) : ⦃ConA rom n r ram⦄ latchBus x ⦃⇓ _ => ConA rom n r ram⦄ := by
  mvcgen [latchBus]
  all_goals (simp_all +zetaDelta [Con])

theorem Cpu.sampleHeld_con (rom n r ram) : ⦃ConA rom n r ram⦄ Cpu.sampleHeld ⦃⇓ _ => ConA rom n r ram⦄ := by
  mvcgen [Cpu.sampleHeld]
  all_goals (simp_all +zetaDelta [Con]; try (split <;> simp_all))

theorem ControlManager.processWrites_con (rom n r ram) :
    ⦃ConA rom n r ram⦄ ControlManager.processWrites ⦃⇓ _ => ConA rom n r ram⦄ := by
  mvcgen [ControlManager.processWrites]
  all_goals (simp_all +zetaDelta [Con])

theorem ControlManager.readRam_con (rom n r ram) (addr : UInt16) :
    ⦃ConA rom n r ram⦄ ControlManager.readRam addr ⦃⇓ _ => ConA rom n r ram⦄ := by
  mvcgen [ControlManager.readRam]
  all_goals (simp_all +zetaDelta [Con])

theorem Cpu.startCpuCycle_con (rom n r ram) (forRead : Bool) :
    ⦃ConA rom n r ram⦄ Cpu.startCpuCycle forRead ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h := liftHw_con rom n n r ram _ (Cpu.startCpuCycleHw_core rom n forRead)
  mvcgen [Cpu.startCpuCycle, h, Cpu.sampleHeld_con, ControlManager.processWrites_con]

theorem Cpu.endCpuCycle_con (rom n r ram) (forRead : Bool) :
    ⦃ConA rom n r ram⦄ Cpu.endCpuCycle forRead ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h := fun d => liftHw_con rom n n r ram _ (Cpu.endCpuCycleHw_core rom n forRead d)
  mvcgen [Cpu.endCpuCycle, h, Cpu.sampleHeld_con]

/-- A read on the bus: RAM and ROM answer with their bytes. -/
theorem memRead_con (rom n r ram) (addr : UInt16) :
    ⦃ConA rom n r ram⦄ memRead addr
    ⦃⇓ v c => ⌜Con rom n r ram c ∧ (addr < 0x2000 → v = ram[(addr &&& 0x07FF).toNat]!) ∧
      (addr ≥ 0x8000 → v = rom[(addr.toNat - 0x8000) % rom.size]!)⌝⦄ := by
  have hm := fun o => liftHw_con_val rom n r ram _ _ (memReadHw_core rom n addr o)
  have hl := latchBus_con rom n r ram
  have hp := ControlManager.readRam_con rom n r ram
  mvcgen [memRead, hm, hl, hp, getOpenBus]
  all_goals first
    | (simp_all +zetaDelta [Con]; done)
    | (refine ⟨by simp_all [Con], fun h => ?_, fun h => ?_⟩ <;>
        first | (exfalso; bv_decide) | (simp_all +zetaDelta [Con]; done))

theorem memRead_keep (rom n r ram) (addr : UInt16) :
    ⦃ConA rom n r ram⦄ memRead addr ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h := memRead_con rom n r ram addr
  mvcgen [h]
  all_goals (intros; simp_all [Con])

/-- A write on the bus: RAM keeps it, and the PPU's control register its NMI bit. -/
theorem memWrite_con (rom n r ram) (addr : UInt16) (v : UInt8) :
    ⦃ConA rom n r ram⦄ memWrite addr v
    ⦃⇓ _ => ConA rom (if addr < 0x2000 then n else nmiAfter n addr v) r
      (if addr < 0x2000 then ram.set! (addr &&& 0x07FF).toNat v else ram)⦄ := by
  have hw := fun o => liftHw_con rom n _ r ram _ (memWriteHw_core rom n addr v o)
  have hl := fun n ram => latchBus_con rom n r ram v
  mvcgen [memWrite, hw, hl, getOpenBus]
  all_goals first
    | (simp_all +zetaDelta [Con]; done)
    | (simp_all +zetaDelta [Con]; refine ⟨fun h => ?_, fun h => ?_⟩ <;> exfalso <;> bv_decide)

theorem memWrite_oam (rom n r ram) (v : UInt8) :
    ⦃ConA rom n r ram⦄ memWrite 0x2004 v ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h := memWrite_con rom n r ram 0x2004 v
  mvcgen [h]
  all_goals simp_all [nmiAfter]

/-! ## DMA

A sprite or sample DMA reads what it likes and writes only to `$2004`. -/

theorem discard_con {α} (rom n r ram) (m : CM α) (h : ⦃ConA rom n r ram⦄ m ⦃⇓ _ => ConA rom n r ram⦄) :
    ⦃ConA rom n r ram⦄ discard m ⦃⇓ _ => ConA rom n r ram⦄ := by
  intro s hs
  have := h s hs
  simp_all [Functor.discard, Functor.mapConst, wp, StateT.run, Id.run, StateT.map, Functor.map]
  exact this

theorem Cpu.processDmaRead_con (rom n r ram) (addr prev : UInt16) (e : Bool) :
    ⦃ConA rom n r ram⦄ Cpu.processDmaRead addr prev e ⦃⇓ _ => ConA rom n r ram⦄ := by
  have hm := memRead_keep rom n r ram
  have hd := fun a => discard_con rom n r ram _ (hm a)
  mvcgen [Cpu.processDmaRead, hm, hd, getOpenBus]

theorem getCpu_core (rom n) : ⦃HwCore rom n⦄ getCpu ⦃⇓ _ => HwCore rom n⦄ := by mvcgen [getCpu]
theorem getApu_core (rom n) : ⦃HwCore rom n⦄ getApu ⦃⇓ _ => HwCore rom n⦄ := by mvcgen [getApu]

/-- `liftHw_con` for a step the monad lifted by itself. -/
theorem lift_con {α} (rom n r ram) (f : M α) (h : ⦃HwCore rom n⦄ f ⦃⇓ _ => HwCore rom n⦄) :
    ⦃ConA rom n r ram⦄ (MonadLift.monadLift f : CM α) ⦃⇓ _ => ConA rom n r ram⦄ :=
  liftHw_con rom n n r ram f h

theorem Cpu.dmaProcessCycle_con (rom n r ram) :
    ⦃ConA rom n r ram⦄ Cpu.dmaProcessCycle ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h1 := fun f => lift_con rom n r ram _ (modCpu_core rom n f)
  have h2 := Cpu.startCpuCycle_con rom n r ram
  mvcgen [Cpu.dmaProcessCycle, h1, h2]

theorem Cpu.dmaLoop_con (rom n r ram) (ra : UInt16) (e : Bool) (fuel : Nat) :
    ∀ (sk : Bool) (prev cnt : UInt16) (sa v : UInt8),
    ⦃ConA rom n r ram⦄ Cpu.dmaLoop ra e sk fuel prev cnt sa v ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h1 := fun f => lift_con rom n r ram _ (modCpu_core rom n f)
  have h2 := lift_con rom n r ram _ (getCpu_core rom n)
  have h3 := lift_con rom n r ram _ (getApu_core rom n)
  have h4 := fun v => lift_con rom n r ram _ (DeltaModulationChannel.setDmcReadBuffer_core rom n v)
  have h5 := Cpu.dmaProcessCycle_con rom n r ram
  have h6 := Cpu.processDmaRead_con rom n r ram
  have h7 := Cpu.endCpuCycle_con rom n r ram
  have h8 := memWrite_oam rom n r ram
  have h9 := fun a => discard_con rom n r ram _ (memRead_keep rom n r ram a)
  induction fuel with
  | zero => intro sk prev cnt sa v; unfold Cpu.dmaLoop; mvcgen
  | succ k ih =>
    intro sk prev cnt sa v
    unfold Cpu.dmaLoop
    mvcgen -trivial [h1, h2, h3, h4, h5, h6, h7, h8, h9, ih]
    all_goals first
      | assumption
      | (intros; refine ih _ _ _ _ _ _ ?_; show Con _ _ _ _ _; simp_all [Con]; done)
      | (intros; simp_all [Con]; done)

theorem Cpu.runPendingDma_con (rom n r ram) (ra : UInt16) :
    ⦃ConA rom n r ram⦄ Cpu.runPendingDma ra ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h1 := fun f => lift_con rom n r ram _ (modCpu_core rom n f)
  have h2 := lift_con rom n r ram _ (getCpu_core rom n)
  have h3 := lift_con rom n r ram _ (getApu_core rom n)
  have h5 := Cpu.startCpuCycle_con rom n r ram
  have h7 := Cpu.endCpuCycle_con rom n r ram
  have h9 := fun a => discard_con rom n r ram _ (memRead_keep rom n r ram a)
  have hl := Cpu.dmaLoop_con rom n r ram ra
  mvcgen -trivial [Cpu.runPendingDma, h1, h2, h3, h5, h7, h9, hl]
  all_goals first
    | assumption
    | (intros; simp_all [Con]; done)

theorem Cpu.processPendingDma_con (rom n r ram) (ra : UInt16) :
    ⦃ConA rom n r ram⦄ Cpu.processPendingDma ra ⦃⇓ _ => ConA rom n r ram⦄ := by
  have h2 := liftHw_con rom n n r ram _ (getCpu_core rom n)
  have h := Cpu.runPendingDma_con rom n r ram ra
  mvcgen [Cpu.processPendingDma, h2, h]

/-- One read cycle of the CPU, with any DMA that runs before it. -/
theorem Cpu.memoryRead_con (rom n r ram) (addr : UInt16) :
    ⦃ConA rom n r ram⦄ Cpu.memoryRead addr
    ⦃⇓ v c => ⌜Con rom n r ram c ∧ (addr < 0x2000 → v = ram[(addr &&& 0x07FF).toNat]!) ∧
      (addr ≥ 0x8000 → v = rom[(addr.toNat - 0x8000) % rom.size]!)⌝⦄ := by
  have h1 := Cpu.processPendingDma_con rom n r ram addr
  have h2 := Cpu.startCpuCycle_con rom n r ram
  have h3 := memRead_con rom n r ram addr
  have h4 := Cpu.endCpuCycle_con rom n r ram
  mvcgen [Cpu.memoryRead, h1, h2, h3, h4]
  all_goals (intros; simp_all [Con])

/-- One write cycle of the CPU. -/
theorem Cpu.memoryWrite_con (rom n r ram) (addr : UInt16) (v : UInt8) :
    ⦃ConA rom n r ram⦄ Cpu.memoryWrite addr v
    ⦃⇓ _ => ConA rom (if addr < 0x2000 then n else nmiAfter n addr v) r
      (if addr < 0x2000 then ram.set! (addr &&& 0x07FF).toNat v else ram)⦄ := by
  have h2 := Cpu.startCpuCycle_con rom n r ram
  have h3 := memWrite_con rom n r ram addr v
  have h4 := fun n ram => Cpu.endCpuCycle_con rom n r ram
  mvcgen [Cpu.memoryWrite, h2, h3, h4]

/-! ## Programs -/

/-- The console agrees with the timing-free state `s`. -/
abbrev Soft.On (rom : ByteArray) (s : Soft) (c : Console) : Prop := Con rom s.nmiOn s.regs s.ram c

theorem Soft.poke_fields (s : Soft) (addr : UInt16) (v : UInt8) :
    (s.poke addr v).regs = s.regs ∧
    (s.poke addr v).nmiOn = (if addr < 0x2000 then s.nmiOn else nmiAfter s.nmiOn addr v) ∧
    (s.poke addr v).ram = (if addr < 0x2000 then s.ram.set! (addr &&& 0x07FF).toNat v else s.ram) := by
  unfold Soft.poke nmiAfter
  split
  · simp
  · split <;> simp_all

/-- A program run on the console is one of the runs the timing-free machine allows. -/
theorem Prog.run_soft {α} (rom : ByteArray) (p : Prog α) : ∀ (s : Soft) (Q : α → Soft → Prop),
    (∀ a s', p.soft rom (fun _ => True) s a s' → Q a s') →
    ⦃fun c => ⌜s.On rom c⌝⦄ p.run ⦃⇓ a c => ⌜∃ s', Q a s' ∧ s'.On rom c⌝⦄ := by
  induction p with
  | done a0 =>
    intro s Q hQ
    unfold Prog.run
    mvcgen
    exact ⟨s, hQ _ _ ⟨rfl, rfl⟩, ‹_›⟩
  | getRegs f ih =>
    intro s Q hQ
    unfold Prog.run
    mvcgen
    rename_i c hc
    have e : c.regs = s.regs := hc.2.2.2.1
    rw [e]
    exact ih s.regs s Q (fun a s' h => hQ a s' h) c hc
  | setRegs r f ih =>
    intro s Q hQ
    have hf := ih () { s with regs := r } Q (fun a s' h => hQ a s' h)
    unfold Prog.run
    mvcgen [hf]
    simp_all +zetaDelta [Soft.On, Con]
  | read addr f ih =>
    intro s Q hQ
    have hr := Cpu.memoryRead_con rom s.nmiOn s.regs s.ram addr
    have hf : ∀ x, ⦃fun c => ⌜(s.On rom c ∧ (addr < 0x2000 → x = s.ram[(addr &&& 0x07FF).toNat]!) ∧
          (addr ≥ 0x8000 → x = rom[(addr.toNat - 0x8000) % rom.size]!))⌝⦄ (f x).run
        ⦃⇓ a c => ⌜∃ s', Q a s' ∧ s'.On rom c⌝⦄ := by
      intro x c hc
      have hon : (s.look addr).On rom c := hc.1
      refine ih x (s.look addr) Q (fun a s' h => hQ a s' ?_) c hon
      simp only [Prog.soft]
      split
      · rename_i hm
        have : x = s.peek rom addr := by
          unfold Soft.peek
          split
          · exact hc.2.1 ‹_›
          · refine hc.2.2 ?_
            simp only [Soft.isMem] at hm
            bv_decide
        rw [← this]; exact h
      · exact ⟨x, h⟩
    unfold Prog.run
    mvcgen [hr, hf]
  | write addr v f ih =>
    intro s Q hQ
    have hw := Cpu.memoryWrite_con rom s.nmiOn s.regs s.ram addr v
    have hf := ih () (s.poke addr v) Q (fun a s' h => hQ a s' h)
    unfold Prog.run
    mvcgen [hw, hf]
    rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have e := Soft.poke_fields s addr v
    exact ⟨h1, by rw [e.2.1]; exact h2, h3, by rw [e.1]; exact h4, by rw [e.2.2]; exact h5⟩
  | cycle f ih =>
    intro s Q hQ
    have hg := liftHw_con rom s.nmiOn s.nmiOn s.regs s.ram _ (getCpu_core rom s.nmiOn)
    have hf := fun x => ih x s Q (fun a s' h => hQ a s' ⟨x, h⟩)
    unfold Prog.run
    mvcgen [hg, hf]
  | takeNmi f ih =>
    intro s Q hQ
    have hg := liftHw_con rom s.nmiOn s.nmiOn s.regs s.ram _ (Cpu.pollNmi_core rom s.nmiOn)
    have hf := fun x => ih x s Q (fun a s' h => hQ a s' ⟨x, trivial, h⟩)
    unfold Prog.run
    mvcgen [hg, hf]
  | quirk q f ih =>
    intro s Q hQ
    have hg := fun g => liftHw_con rom s.nmiOn s.nmiOn s.regs s.ram _ (modCpu_core rom s.nmiOn g)
    have hf := ih () s Q (fun a s' h => hQ a s' h)
    unfold Prog.run
    cases q <;> mvcgen [hg, hf]

end NES
