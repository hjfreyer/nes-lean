import NES.Bare
import Std.Tactic.BVDecide
open Std.Do
set_option linter.deprecated false

namespace NES

/-! ## From the hardware to the console -/

/-- Hardware code does to the console what it does to the hardware: RAM and the buttons
are untouched. `g'` and `o'` are the registers and the bus value it leaves. -/
theorem liftHw_sees {α} (k) (b : Bare) (g' : Regs) (o' : UInt8) (f : M α)
    (h : ∀ v, ⦃HwSees k b.regs b.bus v⦄ f ⦃⇓ _ => HwSees k g' o' v⦄) :
    ⦃Sees k b⦄ liftHw f ⦃⇓ _ => Sees k { b with regs := g', bus := o' }⦄ := by
  intro s hs
  have := h s.hw.ctl.view s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

/-- The same, keeping a fact about the result. -/
theorem liftHw_sees_val {α} (k) (b : Bare) (g' : Regs) (o' : UInt8) (P : α → Prop) (f : M α)
    (h : ∀ v, ⦃HwSees k b.regs b.bus v⦄ f ⦃⇓ a => ⌜P a⌝ ∧ HwSees k g' o' v⦄) :
    ⦃Sees k b⦄ liftHw f ⦃⇓ a => ⌜P a⌝ ∧ Sees k { b with regs := g', bus := o' }⦄ := by
  intro s hs
  have := h s.hw.ctl.view s.hw (by simp_all)
  simp_all [liftHw_apply, wp, StateT.run, Id.run]

theorem Cpu.sampleHeld_sees (k b) : ⦃Sees k b⦄ Cpu.sampleHeld ⦃⇓ _ => Sees k b⦄ := by
  mvcgen [Cpu.sampleHeld]
  all_goals (simp_all +zetaDelta [PortOk]; split <;> simp_all)

/-! ## CPU cycles -/

/-- A pending write to $4016 moves one cycle closer to the pads, on the console as on the
bare machine. -/
theorem PortOk.tick {p : Port} {v : PadsView} {h : Held} (hk : PortOk p v h) (c : ControlManager)
    (hc : c.view = v) : PortOk p.tick (ControlManager.stepWrites h.pad1 h.pad2 c).view h := by
  subst hc
  unfold PortOk at hk ⊢
  obtain ⟨h1, h2, h3, h4, hv⟩ := hk
  rcases hp : p.pending with _ | ⟨w, _ | _⟩
  · simp_all [Port.tick, ControlManager.stepWrites, ControlManager.view]
  · simp only [hp] at hv
    rcases hv with hv | hv <;>
      simp_all [Port.tick, Port.strobe, ControlManager.stepWrites, ControlManager.view, PadsView.mk.injEq]
  · simp only [hp] at hv
    rcases hv with hv | hv <;>
      simp_all [Port.tick, Port.strobe, ControlManager.stepWrites, ControlManager.view, PadsView.mk.injEq]

theorem Cpu.startCpuCycleHw_sees (k g o v) (forRead : Bool) :
    ⦃HwSees k g o v⦄ Cpu.startCpuCycleHw forRead ⦃⇓ _ => HwSees k g o v⦄ := by
  mvcgen [Cpu.startCpuCycleHw, modCpu_sees, getCpu, Ppu.run_sees, Apu.exec_sees]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-- The first half of a CPU cycle moves the clocks, and a pending write to $4016 one
cycle closer to the pads. -/
theorem Cpu.startCpuCycle_sees (k b) (forRead : Bool) :
    ⦃Sees k b⦄ Cpu.startCpuCycle forRead ⦃⇓ _ => Sees k { b with port := b.port.tick }⦄ := by
  have h := liftHw_sees k b b.regs b.bus _ (fun v => Cpu.startCpuCycleHw_sees k b.regs b.bus v forRead)
  mvcgen [Cpu.startCpuCycle, h, Cpu.sampleHeld_sees, ControlManager.processWrites]
  all_goals first
    | (rename_i s hs hw t
       obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
       exact ⟨a1, a2, a3, a4, a5, a6, a7, PortOk.tick a8 _ rfl⟩)
    | (rename_i s hs hw
       obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
       have e : ControlManager.stepWrites s.held.pad1 s.held.pad2 s.hw.ctl = s.hw.ctl := by
         simp only [ControlManager.stepWrites]; split <;> simp_all
       exact ⟨a1, a2, a3, a4, a5, a6, a7, e ▸ PortOk.tick a8 _ rfl⟩)

theorem Cpu.endCpuCycleHw_sees (k g o v) (forRead : Bool) (hI : g.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃HwSees k g o v⦄ Cpu.endCpuCycleHw forRead ⦃⇓ _ => HwSees k g o v⦄ := by
  obtain ⟨a, x, y, sp, pc, ps⟩ := g
  have hm := modCpu_sees k ⟨a, x, y, sp, pc, ps⟩ o v
  have hp := Ppu.run_sees k ⟨a, x, y, sp, pc, ps⟩ o v
  mvcgen [Cpu.endCpuCycleHw, hm, getCpu, hp]
  all_goals first | (simp_all +zetaDelta; done) | (intros; simp_all [Cpu.noDma, Cpu.core])

/-- The second half of a CPU cycle only moves the clocks, as long as the I flag is set:
no interrupt is latched. -/
theorem Cpu.endCpuCycle_sees (k b) (forRead : Bool) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.endCpuCycle forRead ⦃⇓ _ => Sees k b⦄ := by
  have h := liftHw_sees k b b.regs b.bus _ (fun v => Cpu.endCpuCycleHw_sees k b.regs b.bus v forRead hI)
  mvcgen [Cpu.endCpuCycle, h, Cpu.sampleHeld_sees]
  all_goals simp_all

/-! ## Bus cycles -/

theorem latchBus_sees (k g o v) (x : UInt8) : ⦃HwSees k g o v⦄ latchBus x ⦃⇓ _ => HwSees k g x v⦄ := by
  mvcgen [latchBus, modMem]
  all_goals (simp_all +zetaDelta)

theorem getCpu_sees (k g o v) : ⦃HwSees k g o v⦄ getCpu ⦃⇓ c => ⌜c.core = g ∧ c.noDma⌝ ∧ HwSees k g o v⦄ := by
  mvcgen [getCpu]
  all_goals (simp_all +zetaDelta)

theorem Cpu.processPendingDma_sees (k b) (addr : UInt16) :
    ⦃Sees k b⦄ Cpu.processPendingDma addr ⦃⇓ _ => Sees k b⦄ := by
  have h1 := liftHw_sees_val k b b.regs b.bus _ _ (fun v => getCpu_sees k b.regs b.bus v)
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
  have hl : ∀ p x, ⦃Sees k { b with port := p }⦄ liftHw (latchBus x) ⦃⇓ _ => Sees k { b with bus := x, port := p }⦄ :=
    fun p x => liftHw_sees k { b with port := p } b.regs x _ (fun v => latchBus_sees k b.regs b.bus v x)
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
  have hl : ⦃Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, port := b.port.tick }⦄ liftHw (latchBus v)
      ⦃⇓ _ => Sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, bus := v, port := b.port.tick }⦄ :=
    liftHw_sees k { b with ram := b.ram.set! (addr &&& 0x07FF).toNat v, port := b.port.tick } b.regs v _
      (fun w => latchBus_sees k b.regs b.bus w v)
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, hl]
  all_goals simp_all +zetaDelta

theorem memReadHw_rom (k g o v) (addr : UInt16) (h : addr ≥ 0x8000) :
    ⦃HwSees k g o v⦄ memReadHw addr
    ⦃⇓ x => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧
      HwSees k g (k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!) v⦄ := by
  have h2 : ¬ addr < 0x4000 := by revert h; bv_decide
  have h3 : ¬ (addr == 0x4015 || (addr >= 0x4018 && addr <= 0x401A)) = true := by revert h; bv_decide
  have h5 : addr ≥ 0x4020 := by revert h; bv_decide
  have h6 : ¬ addr = 0x4015 := by revert h; bv_decide
  mvcgen [memReadHw, latchBus, modMem]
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
  have hm : ⦃Sees k { b with port := b.port.tick }⦄ liftHw (memReadHw addr)
      ⦃⇓ x => ⌜x = k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!⌝ ∧
        Sees k { b with bus := k.prgRom[(addr.toNat - 0x8000) % k.prgRom.size]!, port := b.port.tick }⦄ :=
    liftHw_sees_val k { b with port := b.port.tick } b.regs _ _ _ (fun v => memReadHw_rom k b.regs b.bus v addr h)
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hm]
  all_goals simp_all +zetaDelta

/-! ## The controller ports -/

theorem ControlManager.readRam_sees (k b) (addr : UInt16) (ha : addr = 0x4016 ∨ addr = 0x4017)
    (hp : b.port.pending = none) :
    ⦃Sees k b⦄ ControlManager.readRam addr
    ⦃⇓ x => ⌜x = (b.port.read addr b.bus).1⌝ ∧ Sees k { b with port := (b.port.read addr b.bus).2 }⦄ := by
  mvcgen [ControlManager.readRam]
  rename_i s hs t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
  unfold PortOk at a8
  simp only [hp] at a8
  obtain ⟨p1, p2, p3, p4, pv⟩ := a8
  simp only [ControlManager.view, PadsView.mk.injEq] at pv
  obtain ⟨v1, v2, v3, v4⟩ := pv
  rcases ha with rfl | rfl <;>
    simp_all +zetaDelta [ControlManager.readPort, Port.read, PortOk, ControlManager.view]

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
  have hl : ⦃Sees k { b with port := (b.port.tick.read addr b.bus).2 }⦄ liftHw (latchBus (b.port.tick.read addr b.bus).1)
      ⦃⇓ _ => Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ :=
    liftHw_sees k { b with port := (b.port.tick.read addr b.bus).2 } b.regs _ _
      (fun v => latchBus_sees k b.regs b.bus v _)
  have h1 : ¬ addr < 0x2000 := by rcases ha with rfl | rfl <;> decide
  have h2 : (addr == 0x4016 || addr == 0x4017) = true := by rcases ha with rfl | rfl <;> decide
  have hl' : ∀ x, ⦃fun s => ⌜x = (b.port.tick.read addr b.bus).1 ∧
        (Sees k { b with port := (b.port.tick.read addr b.bus).2 } s).down⌝⦄ liftHw (latchBus x)
      ⦃⇓ _ => Sees k { b with bus := (b.port.tick.read addr b.bus).1, port := (b.port.tick.read addr b.bus).2 }⦄ := by
    intro x s hs
    obtain ⟨rfl, hs⟩ := hs
    exact hl s hs
  mvcgen [Cpu.memoryRead, Cpu.processPendingDma_sees, Cpu.startCpuCycle_sees, hend, memRead, hr, hl']
  all_goals simp_all +zetaDelta

theorem memWriteHw_port (k g o w) (v : UInt8) :
    ⦃HwSees k g o w⦄ memWriteHw 0x4016 v
    ⦃⇓ _ => fun s => ⌜s.cart = k ∧ s.cpu.core = g ∧ s.cpu.noDma ∧ s.apu.dmc.bytesRemaining = 0 ∧
      s.ppu.control.nmiOnVerticalBlank = false ∧ s.mem.openBus = v ∧
      (s.ctl.view = { w with writePending := 1, writeValue := v } ∨
       s.ctl.view = { w with writePending := 2, writeValue := v })⌝⦄ := by
  mvcgen [memWriteHw, ControlManager.writeRam, modCtl, getCpu, latchBus, modMem]
  all_goals first
    | (rename_i s hs odd t1 t2 ht
       obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := hs
       refine ⟨a1, a2, a3, a4, a5, rfl, ?_⟩
       by_cases ho : (s.cpu.cycleCount &&& 1 != 0) = true <;> simp +zetaDelta [ControlManager.view, ho])
    | (simp_all; done)

/-- A write to $4016 takes one cycle; the pads will see it one or two cycles later. -/
theorem Cpu.memoryWrite_port (k b) (v : UInt8) (hp : b.port.tick.pending = none)
    (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    ⦃Sees k b⦄ Cpu.memoryWrite 0x4016 v
    ⦃⇓ _ => Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄ := by
  have hend : ⦃Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄
      Cpu.endCpuCycle false
      ⦃⇓ _ => Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄ :=
    Cpu.endCpuCycle_sees k _ false hI
  have hw : ⦃Sees k { b with port := b.port.tick }⦄ liftHw (memWriteHw 0x4016 v)
      ⦃⇓ _ => Sees k { b with bus := v, port := { b.port.tick with pending := some (v, false) } }⦄ := by
    intro s hs
    have := memWriteHw_port k b.regs b.bus s.hw.ctl.view v s.hw (by simp_all)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    unfold PortOk at a8
    simp only [hp] at a8
    obtain ⟨p1, p2, p3, p4, pv⟩ := a8
    simp [liftHw_apply, wp, StateT.run, Id.run] at this ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := this
    refine ⟨a1, c1, c2, c3, c4, c5, c6, ?_⟩
    unfold PortOk
    refine ⟨p1, p2, p3, p4, ?_⟩
    simp only [pv] at c7
    exact c7
  mvcgen [Cpu.memoryWrite, Cpu.startCpuCycle_sees, hend, memWrite, hw]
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
