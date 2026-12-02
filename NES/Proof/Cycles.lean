import NES.Proof.Bare
import Std.Tactic.BVDecide
open Std.Do
set_option linter.deprecated false

namespace NES

/-! ## From the hardware to the console -/

/-- Hardware code that keeps the hardware quiet keeps the console looking like the same
bare machine: it cannot touch the registers, the bus, RAM or the buttons. -/
theorem liftHw_sees {α} (k) (b : Bare) (f : M α)
    (h : ∀ v, ⦃HwSees k v⦄ f ⦃⇓ _ => HwSees k v⦄) :
    ⦃Sees k b⦄ liftHw f ⦃⇓ _ => Sees k b⦄ := by
  intro s hs
  have := h s.hw.ctl.view s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

/-- The same, keeping a fact about the result. -/
theorem liftHw_sees_val {α} (k) (b : Bare) (P : α → Prop) (f : M α)
    (h : ∀ v, ⦃HwSees k v⦄ f ⦃⇓ a => ⌜P a⌝ ∧ HwSees k v⦄) :
    ⦃Sees k b⦄ liftHw f ⦃⇓ a => ⌜P a⌝ ∧ Sees k b⦄ := by
  intro s hs
  have := h s.hw.ctl.view s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

theorem latchBus_sees (k b) (x : UInt8) : ⦃Sees k b⦄ latchBus x ⦃⇓ _ => Sees k { b with bus := x }⦄ := by
  mvcgen [latchBus]
  all_goals (simp_all +zetaDelta)

theorem getOpenBus_sees (k b) : ⦃Sees k b⦄ getOpenBus ⦃⇓ o => ⌜o = b.bus⌝ ∧ Sees k b⦄ := by
  mvcgen [getOpenBus]
  all_goals (simp_all +zetaDelta)

theorem Cpu.sampleHeld_sees (k b) : ⦃Sees k b⦄ Cpu.sampleHeld ⦃⇓ _ => Sees k b⦄ := by
  mvcgen [Cpu.sampleHeld]
  all_goals (simp_all +zetaDelta [PortOk]; split <;> simp_all)

/-! ## CPU cycles -/

/-- A pending write to $4016 moves one cycle closer to the pads, on the console as on the
bare machine. -/
theorem PortOk.tick {p : Port} {v : PadsView} {h : Held} (hk : PortOk p v h) (c : ControlManager)
    (hc : c.view = v) :
    PortOk p.tick (ControlManager.stepWrites c).view (ControlManager.strobePads c h) := by
  subst hc
  unfold PortOk at hk ⊢
  obtain ⟨h1, h2, h3, h4, hv⟩ := hk
  have e1 : (ControlManager.strobePads c h).pad1 = h.pad1 := by unfold ControlManager.strobePads; split <;> rfl
  have e2 : (ControlManager.strobePads c h).pad2 = h.pad2 := by unfold ControlManager.strobePads; split <;> rfl
  have e3 : (ControlManager.strobePads c h).next = h.next := by unfold ControlManager.strobePads; split <;> rfl
  rw [e1, e2, e3]
  rcases hp : p.pending with _ | ⟨w, _ | _⟩
  · simp_all [Port.tick, ControlManager.stepWrites, ControlManager.strobePads, ControlManager.view, PadsView.mk.injEq]
  · simp only [hp] at hv
    obtain ⟨q1, q2, hv | hv⟩ := hv <;>
      simp_all [Port.tick, Port.strobe, ControlManager.stepWrites, ControlManager.strobePads, ControlManager.view, PadsView.mk.injEq]
  · simp only [hp] at hv
    rcases hv with ⟨q1, q2, hv⟩ | ⟨q1, q2, hv⟩ <;>
      simp_all [Port.tick, Port.strobe, ControlManager.stepWrites, ControlManager.strobePads, ControlManager.view, PadsView.mk.injEq]

theorem Cpu.startCpuCycleHw_sees (k v) (forRead : Bool) :
    ⦃HwSees k v⦄ Cpu.startCpuCycleHw forRead ⦃⇓ _ => HwSees k v⦄ := by
  mvcgen [Cpu.startCpuCycleHw, modCpu_sees, getCpu, Ppu.run_sees, Apu.exec_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma])

/-- The first half of a CPU cycle moves the clocks, and a pending write to $4016 one
cycle closer to the pads. -/
theorem Cpu.startCpuCycle_sees (k b) (forRead : Bool) :
    ⦃Sees k b⦄ Cpu.startCpuCycle forRead ⦃⇓ _ => Sees k { b with port := b.port.tick }⦄ := by
  have h := liftHw_sees k b _ (fun v => Cpu.startCpuCycleHw_sees k v forRead)
  mvcgen [Cpu.startCpuCycle, h, Cpu.sampleHeld_sees, ControlManager.processWrites]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ‹_ ∧ _›
  exact ⟨a1, a2, a3, a4, a5, a6, a7, PortOk.tick a8 _ rfl⟩

theorem Cpu.endCpuCycleHw_sees (k v) (forRead : Bool) :
    ⦃HwSees k v⦄ Cpu.endCpuCycleHw forRead true ⦃⇓ _ => HwSees k v⦄ := by
  have hm := modCpu_sees k v
  have hp := Ppu.run_sees k v
  mvcgen [Cpu.endCpuCycleHw, hm, getCpu, hp]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma])

/-- The second half of a CPU cycle only moves the clocks, as long as the I flag is set:
no interrupt is latched. -/
theorem Cpu.endCpuCycle_sees (k b) (forRead : Bool) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.endCpuCycle forRead ⦃⇓ _ => Sees k b⦄ := by
  have h : ∀ d : Bool, ⦃fun s => ⌜d = true ∧ (Sees k b s).down⌝⦄ liftHw (Cpu.endCpuCycleHw forRead d)
      ⦃⇓ _ => Sees k b⦄ := by
    intro d s hs
    obtain ⟨rfl, hs⟩ := hs
    exact liftHw_sees k b _ (fun v => Cpu.endCpuCycleHw_sees k v forRead) s hs
  mvcgen [Cpu.endCpuCycle, h, Cpu.sampleHeld_sees]
  all_goals simp_all

/-! ## Bus cycles -/

theorem getCpu_sees (k v) : ⦃HwSees k v⦄ getCpu ⦃⇓ c => ⌜c.noDma⌝ ∧ HwSees k v⦄ := by
  mvcgen [getCpu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.processPendingDma_sees (k b) (addr : UInt16) :
    ⦃Sees k b⦄ Cpu.processPendingDma addr ⦃⇓ _ => Sees k b⦄ := by
  have h1 := liftHw_sees_val k b _ _ (fun v => getCpu_sees k v)
  have h2 : ⦃⌜False⌝⦄ Cpu.runPendingDma addr ⦃⇓ _ => Sees k b⦄ := by intro s h; exact absurd h (by simp)
  mvcgen [Cpu.processPendingDma, h1, h2]
  all_goals simp_all [Cpu.noDma]

/-- A read of RAM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_ram (k b) (addr : UInt16) (h : addr < 0x2000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryRead addr
    ⦃⇓ x => ⌜x = b.ram[(addr &&& 0x07FF).toNat]!⌝ ∧
      Sees k { b with bus := b.ram[(addr &&& 0x07FF).toNat]!, port := b.port.tick }⦄ := by
  have hend : ∀ o p, ⦃Sees k { b with bus := o, port := p }⦄ Cpu.endCpuCycle true
      ⦃⇓ _ => Sees k { b with bus := o, port := p }⦄ := fun o p => Cpu.endCpuCycle_sees k _ true hI
  have hl : ∀ p x, ⦃Sees k { b with port := p }⦄ latchBus x ⦃⇓ _ => Sees k { b with bus := x, port := p }⦄ :=
    fun p x => latchBus_sees k { b with port := p } x
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hl]
  all_goals simp_all +zetaDelta

/-- A write to RAM takes one cycle, stores the byte, and disturbs nothing else. -/
theorem Cpu.memoryWrite_ram (k b) (addr : UInt16) (v : UInt8) (h : addr < 0x2000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryWrite addr v
    ⦃⇓ _ => Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }⦄ := by
  have hend : ⦃Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }⦄
      Cpu.endCpuCycle false
      ⦃⇓ _ => Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }⦄ :=
    Cpu.endCpuCycle_sees k _ false hI
  have hl : ⦃Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, port := b.port.tick }⦄ latchBus v
      ⦃⇓ _ => Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }⦄ :=
    latchBus_sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, port := b.port.tick } v
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, hl]
  all_goals simp_all +zetaDelta

theorem memReadHw_rom (k v) (addr : UInt16) (o : UInt8) (h : addr ≥ 0x8000) :
    ⦃HwSees k v⦄ memReadHw addr o
    ⦃⇓ x => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧ HwSees k v⦄ := by
  have h2 : ¬ addr < 0x4000 := by revert h; bv_decide
  have h3 : ¬ (addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A)) = true := by revert h; bv_decide
  have h5 : addr ≥ 0x4020 := by revert h; bv_decide
  mvcgen [memReadHw]
  all_goals simp_all +zetaDelta [Cartridge.readRam]

set_option maxRecDepth 100000 in
/-- A read of ROM takes one cycle, returns the byte, and disturbs nothing. -/
theorem Cpu.memoryRead_rom (k b) (addr : UInt16) (h : addr ≥ 0x8000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryRead addr
    ⦃⇓ x => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧
      Sees k { b with bus := k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!, port := b.port.tick }⦄ := by
  have hend : ⦃Sees k { b with bus := k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!, port := b.port.tick }⦄
      Cpu.endCpuCycle true
      ⦃⇓ _ => Sees k { b with bus := k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!, port := b.port.tick }⦄ :=
    Cpu.endCpuCycle_sees k _ true hI
  have h1 : ¬ addr < 0x2000 := by revert h; bv_decide
  have h4 : ¬ (addr == 0x4016 || addr == 0x4017) = true := by revert h; bv_decide
  have h6 : (addr != 0x4015) = true := by simp only [bne_iff_ne, ne_eq]; revert h; clear hend; bv_decide
  have hm : ∀ o, ⦃Sees k { b with port := b.port.tick }⦄ liftHw (memReadHw addr o)
      ⦃⇓ x => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧ Sees k { b with port := b.port.tick }⦄ :=
    fun o => liftHw_sees_val k { b with port := b.port.tick } _ _ (fun v => memReadHw_rom k v addr o h)
  have hl : ∀ x, ⦃fun s => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]! ∧
        (Sees k { b with port := b.port.tick } s).down⌝⦄ latchBus x
      ⦃⇓ _ => Sees k { b with bus := k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!, port := b.port.tick }⦄ := by
    intro x s hs
    obtain ⟨rfl, hs⟩ := hs
    exact latchBus_sees k { b with port := b.port.tick } _ s hs
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hm, hl, getOpenBus]
  all_goals simp_all +zetaDelta

/-! ## The controller ports -/

theorem ControlManager.readRam_sees (k b) (addr : UInt16) (ha : addr = 0x4016 ∨ addr = 0x4017)
    (hp : b.port.pending = none) :
    ⦃Sees k b⦄ ControlManager.readRam addr
    ⦃⇓ x => ⌜x = (b.port.read addr b.bus).1⌝ ∧ Sees k { b with port := (b.port.read addr b.bus).2 }⦄ := by
  mvcgen [ControlManager.readRam]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ‹_ ∧ _›
  unfold PortOk at a8
  simp only [hp] at a8
  obtain ⟨p1, p2, p3, p4, q1, q2, pv⟩ := a8
  simp only [ControlManager.view, PadsView.mk.injEq] at pv
  obtain ⟨v3, v4⟩ := pv
  rcases ha with rfl | rfl <;>
    simp_all +zetaDelta [ControlManager.readPort, ControlManager.noteRead, Port.read, PortOk, ControlManager.view]

/-- A read of a controller port takes one cycle and shifts one button out. -/
theorem Cpu.memoryRead_port (k b) (addr : UInt16) (ha : addr = 0x4016 ∨ addr = 0x4017)
    (hp : b.port.tick.pending = none) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryRead addr
    ⦃⇓ x => ⌜x = (b.port.tick.read addr b.bus).1⌝ ∧
      Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ := by
  have hend : ⦃Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄
      Cpu.endCpuCycle true
      ⦃⇓ _ => Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ :=
    Cpu.endCpuCycle_sees k _ true hI
  have hr : ⦃Sees k { b with port := b.port.tick }⦄ ControlManager.readRam addr
      ⦃⇓ x => ⌜x = (b.port.tick.read addr b.bus).1⌝ ∧ Sees k { b with port := (b.port.tick.read addr b.bus).2 }⦄ :=
    ControlManager.readRam_sees k { b with port := b.port.tick } addr ha hp
  have hl : ⦃Sees k { b with port := (b.port.tick.read addr b.bus).2 }⦄ latchBus (b.port.tick.read addr b.bus).1
      ⦃⇓ _ => Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ :=
    latchBus_sees k { b with port := (b.port.tick.read addr b.bus).2 } _
  have h1 : ¬ addr < 0x2000 := by rcases ha with rfl | rfl <;> decide
  have h2 : (addr == 0x4016 || addr == 0x4017) = true := by rcases ha with rfl | rfl <;> decide
  have hl' : ∀ x, ⦃fun s => ⌜x = (b.port.tick.read addr b.bus).1 ∧
        (Sees k { b with port := (b.port.tick.read addr b.bus).2 } s).down⌝⦄ latchBus x
      ⦃⇓ _ => Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ := by
    intro x s hs
    obtain ⟨rfl, hs⟩ := hs
    exact hl s hs
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hr, hl']
  all_goals simp_all +zetaDelta

theorem memWriteHw_port (k w) (v o : UInt8) :
    ⦃HwSees k w⦄ memWriteHw 0x4016 v o
    ⦃⇓ _ => fun s => ⌜s.cart = k ∧ s.cpu.noDma ∧ s.apu.dmc.bytesRemaining = 0 ∧
      s.ppu.control.nmiOnVerticalBlank = false ∧
      (s.ctl.view = { w with writePending := 1, writeValue := v } ∨
       s.ctl.view = { w with writePending := 2, writeValue := v })⌝⦄ := by
  mvcgen [memWriteHw, ControlManager.writeRam, modCtl, getCpu]
  all_goals try (simp_all; done)
  obtain ⟨a1, a2, a3, a4, rfl⟩ := ‹_ ∧ _›
  by_cases ho : ((‹Hw›).cpu.cycleCount &&& 1 != 0) = true <;>
    simp +zetaDelta [ControlManager.view, ho, a1, a3, a4] <;> exact a2

/-- A write to $4016 takes one cycle; the pads will see it one or two cycles later. -/
theorem Cpu.memoryWrite_port (k b) (v : UInt8) (hp : b.port.tick.pending = none)
    (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryWrite 0x4016 v
    ⦃⇓ _ => Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄ := by
  have hend : ⦃Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄
      Cpu.endCpuCycle false
      ⦃⇓ _ => Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄ :=
    Cpu.endCpuCycle_sees k _ false hI
  have hw : ∀ o, ⦃Sees k { b with port := b.port.tick }⦄ liftHw (memWriteHw 0x4016 v o)
      ⦃⇓ _ => Sees k { b with port := { b.port.tick with pending := some (v, false) } }⦄ := by
    intro o s hs
    have := memWriteHw_port k s.hw.ctl.view v o s.hw (by simp_all)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    unfold PortOk at a8
    simp only [hp] at a8
    obtain ⟨p1, p2, p3, p4, q1, q2, pv⟩ := a8
    simp [liftHw_apply, wp, StateT.run, Id.run] at this ⊢
    obtain ⟨c1, c2, c3, c4, c7⟩ := this
    refine ⟨a1, c1, a3, c2, c3, c4, a7, ?_⟩
    unfold PortOk
    refine ⟨p1, p2, p3, p4, q1, q2, ?_⟩
    first | (simp only [pv] at c7; exact c7) | simp_all
  have hl := latchBus_sees k { b with port := { b.port.tick with pending := some (v, false) } } v
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, hw, hl, getOpenBus]
  all_goals simp_all +zetaDelta

/-! ## One bus cycle, whichever it is -/

/-- If the bare machine can do a read cycle, the console does the same. -/
theorem Cpu.memoryRead_bare (k b) (addr : UInt16) (v : UInt8) (b' : Bare) (h : b.read k addr = some (v, b')) :
    ⦃Sees k b⦄ Cpu.memoryRead addr ⦃⇓ x => ⌜x = v⌝ ∧ Sees k b'⦄ := by
  unfold Bare.read at h
  split at h
  · simp at h
  · rename_i hI
    split at h
    · rename_i ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold busByte
      split
      · exact Cpu.memoryRead_ram k b addr ‹_› hI
      · exact Cpu.memoryRead_rom k b addr (by cases ha <;> simp_all) hI
    · split at h
      · rename_i hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Cpu.memoryRead_port k b addr hp.1 hp.2 hI
      · simp at h

/-- If the bare machine can do a write cycle, the console does the same. -/
theorem Cpu.memoryWrite_bare (k b) (addr : UInt16) (v : UInt8) (b' : Bare) (h : b.write addr v = some b') :
    ⦃Sees k b⦄ Cpu.memoryWrite addr v ⦃⇓ _ => Sees k b'⦄ := by
  unfold Bare.write at h
  split at h
  · simp at h
  · rename_i hI
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact Cpu.memoryWrite_ram k b addr v ‹_› hI
    · split at h
      · rename_i hp
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨rfl, hp⟩ := hp
        exact Cpu.memoryWrite_port k b v hp hI
      · simp at h

end NES
