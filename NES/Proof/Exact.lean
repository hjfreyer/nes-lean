import NES.Proof.Cycles
open Std.Do
set_option linter.deprecated false

/-! # The hardware, exactly

`Sees` says what a program can observe. Here: what the hardware has become after a bus
cycle, as a function of what it was and nothing else. -/

namespace NES

theorem CM.bind_apply {α β} (a : CM α) (f : α → CM β) (s : Console) :
    (a >>= f) s = f (a s).1 (a s).2 := rfl

theorem CM.map_apply {α β} (f : α → β) (a : CM α) (s : Console) : (f <$> a) s = (f (a s).1, (a s).2) := rfl

theorem CM.pure_apply {α} (a : α) (s : Console) : (pure a : CM α) s = (a, s) := rfl

theorem CM.get_apply (s : Console) : (get : CM Console) s = (s, s) := rfl

theorem getCpu_apply (h : Hw) : getCpu h = (h.cpu, h) := rfl

theorem liftHw_hw {α} (f : M α) (s : Console) :
    (liftHw f s).2.hw = (f s.hw).2 ∧ (liftHw f s).2.regs = s.regs ∧ (liftHw f s).1 = (f s.hw).1 := by
  rw [liftHw_apply]; exact ⟨rfl, rfl, rfl⟩

theorem Cpu.processPendingDma_idle (addr : UInt16) (s : Console) (h : s.hw.cpu.noDma) :
    Cpu.processPendingDma addr s = ((), s) := by
  have e : s.hw.cpu.needHalt = false := h.1
  simp [Cpu.processPendingDma, CM.bind_apply, liftHw_apply, getCpu_apply, e, CM.pure_apply]

theorem Cpu.sampleHeld_hw (s : Console) : (Cpu.sampleHeld s).2.hw = s.hw ∧ (Cpu.sampleHeld s).2.regs = s.regs := by
  cases s
  simp only [Cpu.sampleHeld, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
  split <;> simp

theorem ControlManager.processWrites_hw (s : Console) :
    (ControlManager.processWrites s).2.hw = { s.hw with ctl := ControlManager.stepWrites s.hw.ctl } ∧
    (ControlManager.processWrites s).2.regs = s.regs := by
  cases s; exact ⟨rfl, rfl⟩

theorem Cpu.startCpuCycle_hw (r : Bool) (s : Console) :
    (Cpu.startCpuCycle r s).2.hw =
      { (Cpu.startCpuCycleHw r s.hw).2 with ctl := ControlManager.stepWrites (Cpu.startCpuCycleHw r s.hw).2.ctl } ∧
    (Cpu.startCpuCycle r s).2.regs = s.regs := by
  simp only [Cpu.startCpuCycle, CM.bind_apply, ControlManager.processWrites_hw, Cpu.sampleHeld_hw, liftHw_hw, and_self]

theorem Cpu.endCpuCycle_hw (r : Bool) (s : Console) :
    (Cpu.endCpuCycle r s).2.hw = (Cpu.endCpuCycleHw r (s.regs.ps &&& PSFlags.interrupt != 0) s.hw).2 ∧
    (Cpu.endCpuCycle r s).2.regs = s.regs := by
  simp only [Cpu.endCpuCycle, CM.bind_apply, Cpu.sampleHeld_hw, liftHw_hw, CM.get_apply, and_self]

theorem latchBus_hw (v : UInt8) (s : Console) :
    (latchBus v s).2.hw = s.hw ∧ (latchBus v s).2.regs = s.regs := by
  cases s; exact ⟨rfl, rfl⟩

theorem getOpenBus_apply (s : Console) : getOpenBus s = (s.bus, s) := rfl

theorem memReadHw_rom_state (addr : UInt16) (o : UInt8) (h : Hw) (ha : addr ≥ 0x8000) :
    (memReadHw addr o h).2 = h := by
  have h2 : ¬ addr < 0x4000 := by revert ha; bv_decide
  have h3 : (addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A)) = false := by revert ha; bv_decide
  have h5 : addr ≥ 0x4020 := by revert ha; bv_decide
  simp [memReadHw, h2, h3, h5, bind, StateT.bind, pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]

theorem memRead_hw_plain (addr : UInt16) (s : Console) (ha : addr < 0x2000 ∨ addr ≥ 0x8000) :
    (memRead addr s).2.hw = s.hw ∧ (memRead addr s).2.regs = s.regs := by
  by_cases h1 : addr < 0x2000
  · simp only [memRead, h1, if_true, CM.bind_apply, CM.get_apply, latchBus_hw, CM.pure_apply, and_self]
  · have h8 : addr ≥ 0x8000 := by cases ha <;> simp_all
    have h4 : (addr == 0x4016 || addr == 0x4017) = false := by revert h8; bv_decide
    have h6 : (addr != 0x4015) = true := by simp only [bne_iff_ne, ne_eq]; revert h8; bv_decide
    simp [memRead, h1, h4, h6, CM.bind_apply, CM.map_apply, getOpenBus_apply, latchBus_hw, CM.pure_apply, liftHw_hw,
      memReadHw_rom_state _ _ _ h8]

/-- A read of RAM or ROM that nothing disturbs moves the hardware by `Hw.rd`. -/
theorem Cpu.memoryRead_hw (addr : UInt16) (s : Console) (h : s.hw.cpu.noDma)
    (hI : s.regs.ps &&& PSFlags.interrupt ≠ 0) (ha : addr < 0x2000 ∨ addr ≥ 0x8000) :
    (Cpu.memoryRead addr s).2.hw = s.hw.rd := by
  have e : (s.regs.ps &&& PSFlags.interrupt != 0) = true := by simpa using hI
  simp only [Cpu.memoryRead, CM.bind_apply, Cpu.processPendingDma_idle addr s h, CM.pure_apply,
    Cpu.endCpuCycle_hw, memRead_hw_plain _ _ ha, Cpu.startCpuCycle_hw, e, Hw.rd, Hw.cycle, id]

theorem ControlManager.readRam_hw (addr : UInt16) (s : Console) :
    (ControlManager.readRam addr s).2.hw = { s.hw with ctl := ControlManager.noteRead s.hw.ctl } ∧
    (ControlManager.readRam addr s).2.regs = s.regs := by
  cases s; exact ⟨rfl, rfl⟩

theorem memRead_hw_port (addr : UInt16) (s : Console) (ha : addr = 0x4016 ∨ addr = 0x4017) :
    (memRead addr s).2.hw = { s.hw with ctl := ControlManager.noteRead s.hw.ctl } ∧
    (memRead addr s).2.regs = s.regs := by
  have h1 : ¬ addr < 0x2000 := by rcases ha with rfl | rfl <;> decide
  have h2 : (addr == 0x4016 || addr == 0x4017) = true := by rcases ha with rfl | rfl <;> decide
  simp [memRead, h1, h2, CM.bind_apply, CM.map_apply, latchBus_hw, ControlManager.readRam_hw]

/-- A read of a controller port that nothing disturbs moves the hardware by `Hw.rdPort`. -/
theorem Cpu.memoryRead_hw_port (addr : UInt16) (s : Console) (h : s.hw.cpu.noDma)
    (hI : s.regs.ps &&& PSFlags.interrupt ≠ 0) (ha : addr = 0x4016 ∨ addr = 0x4017) :
    (Cpu.memoryRead addr s).2.hw = s.hw.rdPort := by
  have e : (s.regs.ps &&& PSFlags.interrupt != 0) = true := by simpa using hI
  simp only [Cpu.memoryRead, CM.bind_apply, Cpu.processPendingDma_idle addr s h, CM.pure_apply,
    Cpu.endCpuCycle_hw, memRead_hw_port _ _ ha, Cpu.startCpuCycle_hw, e, Hw.rdPort, Hw.cycle]

theorem memWrite_hw_ram (addr : UInt16) (v : UInt8) (s : Console) (ha : addr < 0x2000) :
    (memWrite addr v s).2.hw = s.hw ∧ (memWrite addr v s).2.regs = s.regs := by
  cases s
  simp [memWrite, ha, CM.bind_apply, latchBus_hw, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]

theorem memWriteHw_port_eq (v o : UInt8) (h : Hw) :
    memWriteHw 0x4016 v o h = ControlManager.writeRam 0x4016 v h := by
  simp [memWriteHw]

theorem memWrite_hw_port (v : UInt8) (s : Console) :
    (memWrite 0x4016 v s).2.hw = (ControlManager.writeRam 0x4016 v s.hw).2 ∧
    (memWrite 0x4016 v s).2.regs = s.regs := by
  simp [memWrite, CM.bind_apply, latchBus_hw, liftHw_hw, getOpenBus_apply, memWriteHw_port_eq]

/-- A write to RAM that nothing disturbs moves the hardware by `Hw.wr`. -/
theorem Cpu.memoryWrite_hw_ram (addr : UInt16) (v : UInt8) (s : Console)
    (hI : s.regs.ps &&& PSFlags.interrupt ≠ 0) (ha : addr < 0x2000) :
    (Cpu.memoryWrite addr v s).2.hw = s.hw.wr := by
  have e : (s.regs.ps &&& PSFlags.interrupt != 0) = true := by simpa using hI
  simp only [Cpu.memoryWrite, CM.bind_apply, Cpu.endCpuCycle_hw, memWrite_hw_ram _ _ _ ha,
    Cpu.startCpuCycle_hw, e, Hw.wr, Hw.cycle, id]

/-- A write to $4016 that nothing disturbs moves the hardware by `Hw.wrPort`. -/
theorem Cpu.memoryWrite_hw_port (v : UInt8) (s : Console) (hI : s.regs.ps &&& PSFlags.interrupt ≠ 0) :
    (Cpu.memoryWrite 0x4016 v s).2.hw = s.hw.wrPort v := by
  have e : (s.regs.ps &&& PSFlags.interrupt != 0) = true := by simpa using hI
  simp only [Cpu.memoryWrite, CM.bind_apply, Cpu.endCpuCycle_hw, memWrite_hw_port,
    Cpu.startCpuCycle_hw, e, Hw.wrPort, Hw.cycle]

/-- What a read cycle of the bare machine does to its hardware is what the console's does. -/
theorem Cpu.memoryRead_bare_hw (k : Cartridge) (b : Bare) (addr : UInt16) (v : UInt8) (b' : Bare)
    (h : b.read k addr = some (v, b')) (s : Console) (hs : (Sees k b s).down) (hh : s.hw = b.hw.val) :
    (Cpu.memoryRead addr s).2.hw = b'.hw.val := by
  obtain ⟨_, _, hr, hd, _⟩ := hs
  unfold Bare.read at h
  split at h
  · simp at h
  · rename_i hI
    rw [← hr] at hI
    split at h
    · rename_i ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rw [Cpu.memoryRead_hw addr s hd hI ha, hh, Trail.val_rd]
    · split at h
      · rename_i hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        rw [Cpu.memoryRead_hw_port addr s hd hI hp.1, hh, Trail.val_rdPort]
      · simp at h

/-- The same for a write cycle. -/
theorem Cpu.memoryWrite_bare_hw (k : Cartridge) (b : Bare) (addr : UInt16) (v : UInt8) (b' : Bare)
    (h : b.write addr v = some b') (s : Console) (hs : (Sees k b s).down) (hh : s.hw = b.hw.val) :
    (Cpu.memoryWrite addr v s).2.hw = b'.hw.val := by
  obtain ⟨_, _, hr, hd, _⟩ := hs
  unfold Bare.write at h
  split at h
  · simp at h
  · rename_i hI
    rw [← hr] at hI
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      rw [Cpu.memoryWrite_hw_ram addr v s hI ha, hh, Trail.val_wr]
    · split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨rfl, hp⟩ := hp
        rw [Cpu.memoryWrite_hw_port v s hI, hh, Trail.val_wrPort]
      · simp at h

/-- If the bare machine can do a read cycle, the console does the same, hardware included. -/
theorem Cpu.memoryRead_bareHw (k b) (addr : UInt16) (v : UInt8) (b' : Bare) (h : b.read k addr = some (v, b')) :
    ⦃SeesHw k b⦄ Cpu.memoryRead addr ⦃⇓ x => ⌜x = v⌝ ∧ SeesHw k b'⦄ := by
  intro s hs
  have w := Cpu.memoryRead_bare k b addr v b' h s hs.1
  have e := Cpu.memoryRead_bare_hw k b addr v b' h s hs.1 hs.2
  simp [wp, StateT.run, Id.run] at w ⊢
  exact ⟨w.1, w.2, e⟩

/-- If the bare machine can do a write cycle, the console does the same, hardware included. -/
theorem Cpu.memoryWrite_bareHw (k b) (addr : UInt16) (v : UInt8) (b' : Bare) (h : b.write addr v = some b') :
    ⦃SeesHw k b⦄ Cpu.memoryWrite addr v ⦃⇓ _ => SeesHw k b'⦄ := by
  intro s hs
  have w := Cpu.memoryWrite_bare k b addr v b' h s hs.1
  have e := Cpu.memoryWrite_bare_hw k b addr v b' h s hs.1 hs.2
  simp [wp, StateT.run, Id.run] at w ⊢
  exact ⟨w, e⟩

/-- Hardware code that does nothing while the CPU is undisturbed changes nothing. -/
theorem liftHw_idle {α} (k b) (f : M α) (a : α) (h : ∀ hw : Hw, hw.cpu.noDma → f hw = (a, hw)) :
    ⦃SeesHw k b⦄ liftHw f ⦃⇓ x => ⌜x = a⌝ ∧ SeesHw k b⦄ := by
  intro s hs
  have e := h s.hw hs.1.2.2.2.1
  have e2 : liftHw f s = (a, s) := by rw [liftHw_apply, e]
  simp [wp, StateT.run, Id.run, e2]
  exact hs

theorem modCpu_apply (g : Cpu → Cpu) (h : Hw) : modCpu g h = ((), { h with cpu := g h.cpu }) := rfl

theorem Cpu.pollNmi_idle (h : Hw) (hd : h.cpu.noDma) : Cpu.pollNmi h = (false, h) := by
  have e : h.cpu.needNmi = false := hd.2.2.2.2.1
  simp [Cpu.pollNmi, bind, StateT.bind, getCpu_apply, e, pure, StateT.pure]

theorem Cpu.interruptDue_idle (h : Hw) (hd : h.cpu.noDma) : Cpu.interruptDue h = (false, h) := by
  obtain ⟨_, _, _, _, _, e1, _, e2⟩ := hd
  simp [Cpu.interruptDue, bind, StateT.bind, getCpu_apply, e1, e2, pure, StateT.pure]

end NES
