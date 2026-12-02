import NES.Proof.Exact

/-! # The bus-cycle code as a syntax tree

`Bus` is a program over the few things the console's bus-cycle code does to the parts of
the console that are not hardware: read or write a byte of RAM, read a controller port,
sample the buttons, and so on, with hardware code (`hw`) in between. The functions below
repeat the code of `NES.Spec.Cpu` in this form, and `Bus.run` gives the original back. Nothing
runs through `Bus`: it exists so that a statement about every bus cycle can be proved by
one induction over the tree. -/

namespace NES

inductive Bus (α : Type) : Type 1 where
  | done : α → Bus α
  | hw {β : Type} : M β → (β → Bus α) → Bus α
  | ramGet : Nat → (UInt8 → Bus α) → Bus α
  | ramSet : Nat → UInt8 → (Unit → Bus α) → Bus α
  | portRead : UInt16 → (UInt8 → Bus α) → Bus α
  | sample : (Unit → Bus α) → Bus α
  | writes : (Unit → Bus α) → Bus α
  | getBus : (UInt8 → Bus α) → Bus α
  | latch : UInt8 → (Unit → Bus α) → Bus α
  | getRegs : (Regs → Bus α) → Bus α
  | setRegs : Regs → (Unit → Bus α) → Bus α

namespace Bus

def bind {α β} : Bus α → (α → Bus β) → Bus β
  | done a, f => f a
  | hw m k, f => hw m fun b => (k b).bind f
  | ramGet i k, f => ramGet i fun v => (k v).bind f
  | ramSet i v k, f => ramSet i v fun u => (k u).bind f
  | portRead a k, f => portRead a fun v => (k v).bind f
  | sample k, f => sample fun u => (k u).bind f
  | writes k, f => writes fun u => (k u).bind f
  | getBus k, f => getBus fun v => (k v).bind f
  | latch v k, f => latch v fun u => (k u).bind f
  | getRegs k, f => getRegs fun r => (k r).bind f
  | setRegs r k, f => setRegs r fun u => (k u).bind f

instance : Monad Bus where
  pure := done
  bind := bind

instance : MonadLift M Bus := ⟨fun m => hw m done⟩

/-- Store a byte of RAM (the body of `memWrite`). -/
def setRam (i : Nat) (v : UInt8) : CM Unit :=
  modify fun s => match s with
    | ⟨h0, regs, bus, ram, held⟩ => ⟨h0, regs, bus, ram.set! i v, held⟩

/-- Replace the registers (as `Prog.run` does). -/
def putRegs (r : Regs) : CM Unit :=
  modify fun s => match s with
    | ⟨h0, _, bus, ram, held⟩ => ⟨h0, r, bus, ram, held⟩

/-- The program on the console. -/
def run {α} : Bus α → CM α
  | done a => pure a
  | hw m k => do (k (← liftHw m)).run
  | ramGet i k => do (k (← get).ram[i]!).run
  | ramSet i v k => do setRam i v; (k ()).run
  | portRead a k => do (k (← ControlManager.readRam a)).run
  | sample k => do Cpu.sampleHeld; (k ()).run
  | writes k => do ControlManager.processWrites; (k ()).run
  | getBus k => do (k (← getOpenBus)).run
  | latch v k => do latchBus v; (k ()).run
  | getRegs k => do (k (← get).regs).run
  | setRegs r k => do putRegs r; (k ()).run

theorem run_pure {α} (a : α) : (pure a : Bus α).run = pure a := rfl

theorem run_bind {α β} (p : Bus α) (f : α → Bus β) :
    (p >>= f).run = p.run >>= fun a => (f a).run := by
  show (p.bind f).run = _
  induction p with
  | done a => rfl
  | hw m k ih => simp only [bind, run, ih]; rfl
  | ramGet i k ih => simp only [bind, run, ih]; rfl
  | ramSet i v k ih => simp only [bind, run, ih]; rfl
  | portRead a k ih => simp only [bind, run, ih]; rfl
  | sample k ih => simp only [bind, run, ih]; rfl
  | writes k ih => simp only [bind, run, ih]; rfl
  | getBus k ih => simp only [bind, run, ih]; rfl
  | latch v k ih => simp only [bind, run, ih]; rfl
  | getRegs k ih => simp only [bind, run, ih]; rfl
  | setRegs r k ih => simp only [bind, run, ih]; rfl

theorem run_lift {α} (m : M α) : (liftM m : Bus α).run = liftHw m := rfl
theorem run_lift' {α} (m : M α) : (MonadLiftT.monadLift m : Bus α).run = liftHw m := rfl
theorem run_map {α β} (f : α → β) (p : Bus α) : (f <$> p).run = f <$> p.run := by
  show (p >>= fun a => pure (f a)).run = _
  rw [run_bind]; rfl
theorem run_discard {α} (p : Bus α) : (discard p).run = discard p.run := by
  show (p >>= fun _ => pure ()).run = _
  rw [run_bind]; rfl
theorem run_done {α} (a : α) : (done a).run = pure a := rfl
theorem run_ite {α} (c : Prop) [Decidable c] (a b : Bus α) :
    (if c then a else b).run = if c then a.run else b.run := by split <;> rfl
theorem run_ramGet (i : Nat) : (ramGet i done).run = (do return (← get).ram[i]!) := rfl
theorem run_ramSet (i : Nat) (v : UInt8) : (ramSet i v done).run = setRam i v := rfl
theorem run_portRead (a : UInt16) : (portRead a done).run = ControlManager.readRam a := rfl
theorem run_sample : (sample done).run = Cpu.sampleHeld := rfl
theorem run_writes : (writes done).run = ControlManager.processWrites := rfl
theorem run_getBus : (getBus done).run = getOpenBus := rfl
theorem run_latch (v : UInt8) : (latch v done).run = latchBus v := rfl
theorem run_getRegs : (getRegs done).run = (do return (← get).regs) := rfl
theorem run_setRegs (r : Regs) : (setRegs r done).run = putRegs r := rfl

/-- Rewrite `Bus.run` of a program built with `do` into console code. -/
macro "bus_run" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$ls,*, run_map, run_discard, run_bind, run_pure, run_lift, run_lift', run_done, run_ite, run_ramGet, run_ramSet,
    run_portRead, run_sample, run_writes, run_getBus, run_latch, run_getRegs, run_setRegs,
    bind_pure, pure_bind, bind_assoc, bind_pure_comp, map_pure])
macro "bus_run" : tactic => `(tactic| bus_run [run_pure])

end Bus

/-! ## The code of `NES.Spec.Cpu`, again -/

def memReadB (addr : UInt16) : Bus UInt8 := do
  if addr < 0x2000 then
    let value ← Bus.ramGet (addr &&& 0x07FF).toNat .done
    Bus.latch value .done
    return value
  else if addr == 0x4016 || addr == 0x4017 then
    let value ← Bus.portRead addr .done
    Bus.latch value .done
    return value
  else
    let value ← (memReadHw addr (← Bus.getBus .done) : M UInt8)
    if addr != 0x4015 then
      Bus.latch value .done
    return value

theorem memReadB_run (addr : UInt16) : (memReadB addr).run = memRead addr := by
  unfold memReadB memRead
  split
  · rfl
  · split
    · rfl
    · bus_run

def memWriteB (addr : UInt16) (value : UInt8) : Bus Unit := do
  if addr < 0x2000 then
    Bus.ramSet (addr &&& 0x07FF).toNat value .done
  else (memWriteHw addr value (← Bus.getBus .done) : M Unit)
  Bus.latch value .done

theorem memWriteB_run (addr : UInt16) (value : UInt8) : (memWriteB addr value).run = memWrite addr value := by
  unfold memWriteB memWrite
  split
  · rfl
  · bus_run

namespace Cpu

def startCpuCycleB (forRead : Bool) : Bus Unit := do
  (startCpuCycleHw forRead : M Unit)
  Bus.sample .done
  Bus.writes .done

theorem startCpuCycleB_run (forRead : Bool) : (startCpuCycleB forRead).run = startCpuCycle forRead := rfl

def endCpuCycleB (forRead : Bool) : Bus Unit := do
  (endCpuCycleHw forRead ((← Bus.getRegs .done).ps &&& PSFlags.interrupt != 0) : M Unit)
  Bus.sample .done

theorem endCpuCycleB_run (forRead : Bool) : (endCpuCycleB forRead).run = endCpuCycle forRead := rfl

def processDmaReadB (addr prevReadAddress : UInt16) (enableInternalRegReads : Bool) : Bus (UInt8 × UInt16) := do
  if !enableInternalRegReads then
    let val ← if addr >= 0x4000 && addr <= 0x401F then Bus.getBus .done else memReadB addr
    return (val, addr)
  else
    let internalAddr := 0x4000 ||| (addr &&& 0x1F)
    let isSameAddress := internalAddr == addr
    let mut val : UInt8 := 0
    if internalAddr == 0x4015 then
      val ← memReadB internalAddr
      if !isSameAddress then
        discard <| memReadB addr
    else if internalAddr == 0x4016 || internalAddr == 0x4017 then
      if prevReadAddress == internalAddr then
        val ← Bus.getBus .done
      else
        val ← memReadB internalAddr
      if !isSameAddress then
        let obMask : UInt8 := 0xE0
        let externalValue ← memReadB addr
        val := (externalValue &&& obMask) ||| ((val &&& ~~~obMask) &&& (externalValue &&& ~~~obMask))
    else
      val ← memReadB addr
    return (val, internalAddr)

theorem processDmaReadB_run (addr prev : UInt16) (e : Bool) :
    (processDmaReadB addr prev e).run = processDmaRead addr prev e := by
  unfold processDmaReadB processDmaRead
  bus_run [memReadB_run]

def dmaProcessCycleB : Bus Unit := do
  (modCpu fun c =>
    if c.abortDmcDma then
      { c with dmcDmaRunning := false, abortDmcDma := false, needDummyRead := false, needHalt := false }
    else if c.needHalt then { c with needHalt := false }
    else if c.needDummyRead then { c with needDummyRead := false }
    else c : M Unit)
  startCpuCycleB true

theorem dmaProcessCycleB_run : dmaProcessCycleB.run = dmaProcessCycle := rfl

def dmaLoopB (readAddress : UInt16) (enableInternalRegReads skipDummyReads : Bool) :
    Nat → UInt16 → UInt16 → UInt8 → UInt8 → Bus Unit
  | 0, _, _, _, _ => pure ()
  | fuel + 1, prevReadAddress, spriteDmaCounter, spriteReadAddr, readValue => do
    let c ← (getCpu : M Cpu)
    if c.dmcDmaRunning || c.spriteDmaTransfer then
      let getCycle := c.cycleCount &&& 0x01 == 0
      if getCycle then
        if c.dmcDmaRunning && !c.needHalt && !c.needDummyRead then
          dmaProcessCycleB
          let (v, prev) ← processDmaReadB (← (getApu : M Apu)).dmc.currentAddr prevReadAddress enableInternalRegReads
          endCpuCycleB true
          (modCpu fun c => { c with dmcDmaRunning := false, abortDmcDma := false } : M Unit)
          (DeltaModulationChannel.setDmcReadBuffer v : M Unit)
          dmaLoopB readAddress enableInternalRegReads skipDummyReads fuel prev spriteDmaCounter spriteReadAddr v
        else if c.spriteDmaTransfer then
          dmaProcessCycleB
          let addr := c.spriteDmaOffset.toUInt16 * 0x100 + spriteReadAddr.toUInt16
          let (v, prev) ← processDmaReadB addr prevReadAddress enableInternalRegReads
          endCpuCycleB true
          dmaLoopB readAddress enableInternalRegReads skipDummyReads fuel prev (spriteDmaCounter + 1) (spriteReadAddr + 1) v
        else
          dmaProcessCycleB
          if !skipDummyReads then
            discard <| memReadB readAddress
          endCpuCycleB true
          dmaLoopB readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress spriteDmaCounter spriteReadAddr readValue
      else
        if c.spriteDmaTransfer && spriteDmaCounter &&& 0x01 != 0 then
          dmaProcessCycleB
          memWriteB 0x2004 readValue
          endCpuCycleB true
          if spriteDmaCounter + 1 == 0x200 then
            (modCpu fun c => { c with spriteDmaTransfer := false } : M Unit)
          dmaLoopB readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress (spriteDmaCounter + 1) spriteReadAddr readValue
        else
          dmaProcessCycleB
          if !skipDummyReads then
            discard <| memReadB readAddress
          endCpuCycleB true
          dmaLoopB readAddress enableInternalRegReads skipDummyReads fuel prevReadAddress spriteDmaCounter spriteReadAddr readValue

theorem dmaLoopB_run (ra : UInt16) (e sk : Bool) (fuel : Nat) (prev cnt : UInt16) (sa rv : UInt8) :
    (dmaLoopB ra e sk fuel prev cnt sa rv).run = dmaLoop ra e sk fuel prev cnt sa rv := by
  induction fuel generalizing prev cnt sa rv with
  | zero => rfl
  | succ n ih =>
    unfold dmaLoopB dmaLoop
    bus_run [memReadB_run, memWriteB_run, processDmaReadB_run, dmaProcessCycleB_run, endCpuCycleB_run, ih]
    rfl

def runPendingDmaB (readAddress : UInt16) : Bus Unit := do
  let c ← (getCpu : M Cpu)
  let enableInternalRegReads := readAddress &&& 0xFFE0 == 0x4000
  let isInputAddr := readAddress == 0x4016 || readAddress == 0x4017
  let skipFirstInputClock :=
    enableInternalRegReads && c.dmcDmaRunning && isInputAddr &&
      (← (getApu : M Apu)).dmc.currentAddr &&& 0x1F == readAddress &&& 0x1F
  let skipDummyReads := isInputAddr
  (modCpu fun c => { c with needHalt := false } : M Unit)
  startCpuCycleB true
  let abort := (← (getCpu : M Cpu)).abortDmcDma
  if abort && isInputAddr then
    pure ()
  else if !skipFirstInputClock then
    discard <| memReadB readAddress
  endCpuCycleB true
  if (← (getCpu : M Cpu)).abortDmcDma then
    (modCpu fun c => { c with dmcDmaRunning := false, abortDmcDma := false } : M Unit)
    if !(← (getCpu : M Cpu)).spriteDmaTransfer then
      (modCpu fun c => { c with needDummyRead := false } : M Unit)
      return
  dmaLoopB readAddress enableInternalRegReads skipDummyReads 2048 readAddress 0 0 0

theorem runPendingDmaB_run (ra : UInt16) : (runPendingDmaB ra).run = runPendingDma ra := by
  unfold runPendingDmaB runPendingDma
  bus_run [memReadB_run, startCpuCycleB_run, endCpuCycleB_run, dmaLoopB_run]
  rfl

def processPendingDmaB (readAddress : UInt16) : Bus Unit := do
  if (← (getCpu : M Cpu)).needHalt then
    runPendingDmaB readAddress

theorem processPendingDmaB_run (ra : UInt16) : (processPendingDmaB ra).run = processPendingDma ra := by
  unfold processPendingDmaB processPendingDma
  bus_run [runPendingDmaB_run]

def memoryReadB (addr : UInt16) : Bus UInt8 := do
  processPendingDmaB addr
  startCpuCycleB true
  let value ← memReadB addr
  endCpuCycleB true
  return value

theorem memoryReadB_run (addr : UInt16) : (memoryReadB addr).run = memoryRead addr := by
  unfold memoryReadB memoryRead
  bus_run [processPendingDmaB_run, startCpuCycleB_run, endCpuCycleB_run, memReadB_run]

def memoryWriteB (addr : UInt16) (value : UInt8) : Bus Unit := do
  startCpuCycleB false
  memWriteB addr value
  endCpuCycleB false

theorem memoryWriteB_run (addr : UInt16) (value : UInt8) : (memoryWriteB addr value).run = memoryWrite addr value := by
  unfold memoryWriteB memoryWrite
  bus_run [startCpuCycleB_run, endCpuCycleB_run, memWriteB_run]

end Cpu

/-- A CPU program as a bus program: every access becomes a full cycle. -/
def Prog.toBus {α} : Prog α → Bus α
  | .done a => .done a
  | .getRegs k => .getRegs fun r => (k r).toBus
  | .setRegs r k => .setRegs r fun u => (k u).toBus
  | .read addr k => Cpu.memoryReadB addr >>= fun v => (k v).toBus
  | .write addr v k => Cpu.memoryWriteB addr v >>= fun u => (k u).toBus
  | .cycle k => .hw getCpu fun c => (k c.cycleCount).toBus
  | .takeNmi k => .hw Cpu.pollNmi fun b => (k b).toBus
  | .quirk q k =>
    .hw (match q with
      | .branch => modCpu fun c => if c.runIrq && !c.prevRunIrq then { c with runIrq := false } else c
      | .afterBrk => modCpu fun c => { c with prevNeedNmi := false }
      | .jam => modCpu fun c => { c with prevRunIrq := false, prevNeedNmi := false }) fun u => (k u).toBus

theorem Prog.toBus_run {α} (p : Prog α) : p.toBus.run = p.run := by
  induction p with
  | done a => rfl
  | getRegs k ih => simp only [Prog.toBus, Bus.run, Prog.run, ih]
  | setRegs r k ih => simp only [Prog.toBus, Bus.run, Prog.run, ih]; rfl
  | read addr k ih => simp only [Prog.toBus, Bus.run_bind, Prog.run, ih, Cpu.memoryReadB_run]
  | write addr v k ih => simp only [Prog.toBus, Bus.run_bind, Prog.run, ih, Cpu.memoryWriteB_run]
  | cycle k ih => simp only [Prog.toBus, Bus.run, Prog.run, ih]
  | takeNmi k ih => simp only [Prog.toBus, Bus.run, Prog.run, ih]
  | quirk q k ih => cases q <;> simp only [Prog.toBus, Bus.run, Prog.run, ih]

namespace Cpu

def execB : Bus Unit := do
  instr.toBus
  if (← (interruptDue : M Bool)) then
    irq.toBus

theorem execB_run : execB.run = exec := by
  unfold execB exec
  bus_run [Prog.toBus_run]

end Cpu

end NES
