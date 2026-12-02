import NES.Proof.Refine

/-! # Stepping the bare machine by hand

Rules for working out what an instruction does to a bare machine whose RAM, registers and
buttons are not known, only its program counter and the code there. `Prog.bare_bind`
turns a program run into its parts; the `bare_*` rules run the parts. The tactic
`bare_step [facts]` puts them together: given the opcode and operand bytes as facts, it
rewrites `b.step k` to the state after the instruction. -/

namespace NES

theorem Prog.bare_bind {α β} (k : Cartridge) (p : Prog α) (f : α → Prog β) : ∀ b : Bare,
    (p >>= f).bare k b = (p.bare k b).bind fun r => (f r.1).bare k r.2 := by
  show ∀ b, (Prog.bind p f).bare k b = _
  induction p with
  | done a => intro b; simp [Prog.bind, Prog.bare]
  | getRegs g ih => intro b; simp [Prog.bind, Prog.bare, ih]
  | setRegs r g ih => intro b; simp [Prog.bind, Prog.bare, ih]
  | read a g ih => intro b; simp only [Prog.bind, Prog.bare]; split <;> simp [ih]
  | write a v g ih => intro b; simp only [Prog.bind, Prog.bare]; split <;> simp [ih]
  | cycle g ih => intro b; simp [Prog.bind, Prog.bare]
  | takeNmi g ih => intro b; simp [Prog.bind, Prog.bare]
  | quirk q g ih => intro b; simp [Prog.bind, Prog.bare, ih]

theorem Prog.bare_pure {α} (k) (a : α) (b : Bare) : (pure a : Prog α).bare k b = some (a, b) := rfl

theorem Prog.bare_map {α β} (k : Cartridge) (g : α → β) (p : Prog α) (b : Bare) :
    (g <$> p).bare k b = (p.bare k b).map fun r => (g r.1, r.2) := by
  have e : g <$> p = p >>= fun a => pure (g a) := rfl
  rw [e, Prog.bare_bind]
  cases p.bare k b <;> simp [Prog.bare_pure]

theorem Prog.bare_getRegs (k) (b : Bare) : Cpu.getRegs.bare k b = some (b.regs, b) := rfl

theorem Prog.bare_modRegs (k) (f : Regs → Regs) (b : Bare) :
    (Cpu.modRegs f).bare k b = some ((), { b with regs := f b.regs }) := rfl

theorem Prog.bare_busRead (k) (a : UInt16) (b : Bare) : (Cpu.busRead a).bare k b = b.read k a := by
  simp only [Cpu.busRead, Prog.bare]; split <;> simp_all

theorem Prog.bare_busWrite (k) (a : UInt16) (v : UInt8) (b : Bare) :
    (Cpu.busWrite a v).bare k b = (b.write a v).map fun b' => ((), b') := by
  simp only [Cpu.busWrite, Prog.bare]; split <;> simp_all

theorem Prog.bare_quirk (k) (q : Quirk) (b : Bare) : (Cpu.quirk q).bare k b = some ((), b) := rfl

/-- A read of ROM. -/
theorem Bare.read_rom (k) (b : Bare) (a : UInt16) (ha : a ≥ 0x8000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k a = some (busByte b.ram k a, { b with bus := busByte b.ram k a, port := b.port.tick, hw := b.hw.rd }) := by
  simp [Bare.read, hI, ha]

/-- A read of RAM. -/
theorem Bare.read_ram (k) (b : Bare) (a : UInt16) (ha : a < 0x2000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k a = some (b.ram[(a &&& 0x07FF).toNat]!,
      { b with bus := b.ram[(a &&& 0x07FF).toNat]!, port := b.port.tick, hw := b.hw.rd }) := by
  simp [Bare.read, hI, ha, busByte]

/-- A write to RAM. -/
theorem Bare.write_ram (b : Bare) (a : UInt16) (v : UInt8) (ha : a < 0x2000)
    (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.write a v = some { b with ram := b.ram.set! (a &&& 0x07FF).toNat v, bus := v, port := b.port.tick, hw := b.hw.wr } := by
  simp [Bare.write, hI, ha]

theorem Bare.steps_zero (k) (b : Bare) : Bare.steps k 0 b = some b := rfl
theorem Bare.steps_succ_eq (k) (n : Nat) (b : Bare) :
    Bare.steps k (n + 1) b = (b.step k).bind (Bare.steps k n) := rfl

/-- Instructions add up. -/
theorem Bare.steps_add (k) (m n : Nat) : ∀ (b b1 b2 : Bare), Bare.steps k m b = some b1 →
    Bare.steps k n b1 = some b2 → Bare.steps k (m + n) b = some b2 := by
  induction m with
  | zero => intro b b1 b2 h1 h2; simp only [Bare.steps, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ m ih =>
    intro b b1 b2 h1 h2
    obtain ⟨c, hc, h1'⟩ := Bare.steps_succ k m b b1 h1
    have := ih c b1 b2 h1' h2
    rw [show m + 1 + n = (m + n) + 1 by omega, Bare.steps_succ_eq, hc]
    exact this

theorem Prog.bare_mapConst {α β} (k : Cartridge) (a : β) (p : Prog α) (b : Bare) :
    (Functor.mapConst a p).bare k b = (p.bare k b).map fun r => (a, r.2) := by
  have e : Functor.mapConst a p = (fun _ => a) <$> p := rfl
  rw [e, Prog.bare_map]

/-! ## The stack -/

theorem stack_lt (sp : UInt8) : sp.toUInt16 + 256 < 0x2000 := by
  rw [UInt16.lt_iff_toNat_lt]; simp; have := sp.toNat_lt; omega

theorem stack_idx (sp : UInt8) : ((sp.toUInt16 + 256) &&& 0x07FF).toNat = 0x100 + sp.toNat := by
  have h : (sp.toUInt16 + 256) &&& 0x07FF = sp.toUInt16 + 256 := by bv_decide
  rw [h]; simp; have := sp.toNat_lt; omega

/-- A push. -/
theorem Bare.write_stack (b : Bare) (sp v : UInt8) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.write (sp.toUInt16 + 256) v =
      some { b with ram := b.ram.set! (0x100 + sp.toNat) v, bus := v, port := b.port.tick, hw := b.hw.wr } := by
  rw [Bare.write_ram b _ v (stack_lt sp) hI, stack_idx]

/-- A pull. -/
theorem Bare.read_stack (k) (b : Bare) (sp : UInt8) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k (256 + sp.toUInt16) = some (b.ram[0x100 + sp.toNat]!,
      { b with bus := b.ram[0x100 + sp.toNat]!, port := b.port.tick, hw := b.hw.rd }) := by
  rw [UInt16.add_comm, Bare.read_ram k b _ (stack_lt sp) hI, stack_idx]

/-! ## The controller ports -/

/-- A write to $4016: it reaches the pads two cycles later. -/
theorem Bare.write_4016 (b : Bare) (v : UInt8) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.write 0x4016 v = if b.port.tick.pending = none then
      some { b with bus := v, port := { b.port.tick with pending := some (v, false) }, hw := b.hw.wrPort v } else none := by
  simp [Bare.write, hI]

theorem Bare.read_4016 (k) (b : Bare) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k 0x4016 = if b.port.tick.pending = none then some ((b.port.tick.read 0x4016 b.bus).1,
      { b with bus := (b.port.tick.read 0x4016 b.bus).1, port := (b.port.tick.read 0x4016 b.bus).2, hw := b.hw.rdPort }) else none := by
  simp [Bare.read, hI]

theorem Bare.read_4017 (k) (b : Bare) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k 0x4017 = if b.port.tick.pending = none then some ((b.port.tick.read 0x4017 b.bus).1,
      { b with bus := (b.port.tick.read 0x4017 b.bus).1, port := (b.port.tick.read 0x4017 b.bus).2, hw := b.hw.rdPort }) else none := by
  simp [Bare.read, hI]

/-! ## The I flag survives everything but `sei`, `cli`, `plp` and `rti` -/

@[simp] theorem Cpu.zn_I (ps v : UInt8) : Cpu.zn ps v &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [Cpu.zn, PSFlags.zero, PSFlags.negative, PSFlags.interrupt]
  split
  · bv_decide
  · split <;> bv_decide

@[simp] theorem Cpu.znClear_I (ps v : UInt8) :
    Cpu.znClear ps v &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [Cpu.znClear, Cpu.zn_I]
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.interrupt]; bv_decide

@[simp] theorem PSFlags.ite_and (c : Prop) [Decidable c] (p q m : UInt8) :
    (if c then p else q) &&& m = if c then p &&& m else q &&& m := by
  split <;> rfl

@[simp] theorem PSFlags.clrCNZ_I (ps : UInt8) :
    ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero) &&& PSFlags.interrupt =
      ps &&& PSFlags.interrupt := by
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.interrupt, PSFlags.carry]; bv_decide

@[simp] theorem PSFlags.setC_I (ps : UInt8) :
    (ps ||| PSFlags.carry) &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [PSFlags.interrupt, PSFlags.carry]; bv_decide

/-! ## The carry and zero flags -/

@[simp] theorem Cpu.zn_C (ps v : UInt8) : Cpu.zn ps v &&& PSFlags.carry = ps &&& PSFlags.carry := by
  simp only [Cpu.zn, PSFlags.zero, PSFlags.negative, PSFlags.carry]
  split
  · bv_decide
  · split <;> bv_decide

@[simp] theorem Cpu.znClear_C (ps v : UInt8) :
    Cpu.znClear ps v &&& PSFlags.carry = ps &&& PSFlags.carry := by
  simp only [Cpu.znClear, Cpu.zn_C]
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.carry]; bv_decide

@[simp] theorem PSFlags.clrCNZ_C (ps : UInt8) :
    ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero) &&& PSFlags.carry = 0 := by
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.carry]; bv_decide

@[simp] theorem PSFlags.setC_C (ps : UInt8) : (ps ||| PSFlags.carry) &&& PSFlags.carry = PSFlags.carry := by
  simp only [PSFlags.carry]; bv_decide

@[simp] theorem PSFlags.carry_ne_zero : PSFlags.carry ≠ 0 := by decide
@[simp] theorem PSFlags.zero_ne_zero : PSFlags.zero ≠ 0 := by decide

/-- After a load, transfer, increment or decrement, the Z flag says whether the value is
zero. -/
@[simp] theorem Cpu.znClear_Z (ps v : UInt8) :
    Cpu.znClear ps v &&& PSFlags.zero = if v = 0 then PSFlags.zero else 0 := by
  simp only [Cpu.znClear, Cpu.zn, PSFlags.zero, PSFlags.negative]
  split
  · simp_all; bv_decide
  · rename_i h; simp at h; simp only [h, ite_false]; split <;> bv_decide

/-! ## Flags after a compare, and the rest of the bit bookkeeping -/

@[simp] theorem PSFlags.setZ_I (ps : UInt8) : (ps ||| PSFlags.zero) &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [PSFlags.interrupt, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.setN_I (ps : UInt8) :
    (ps ||| PSFlags.negative) &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [PSFlags.interrupt, PSFlags.negative]; bv_decide
@[simp] theorem PSFlags.clrNZ_I (ps : UInt8) :
    ps &&& ~~~(PSFlags.negative ||| PSFlags.zero) &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [PSFlags.interrupt, PSFlags.negative, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.setZ_Z (ps : UInt8) : (ps ||| PSFlags.zero) &&& PSFlags.zero = PSFlags.zero := by
  simp only [PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.setN_Z (ps : UInt8) : (ps ||| PSFlags.negative) &&& PSFlags.zero = ps &&& PSFlags.zero := by
  simp only [PSFlags.negative, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.setC_Z (ps : UInt8) : (ps ||| PSFlags.carry) &&& PSFlags.zero = ps &&& PSFlags.zero := by
  simp only [PSFlags.carry, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.clrCNZ_Z (ps : UInt8) :
    ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero) &&& PSFlags.zero = 0 := by
  simp only [PSFlags.carry, PSFlags.negative, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.zero_ne_zero' : (0 = PSFlags.zero) = False := by decide

/-! ## The flags no load, shift, compare or transfer touches -/

/-- I, D, V and the two bits with no flag: everything but C, Z and N. -/
def PSFlags.kept : UInt8 := 0x7C

@[simp] theorem Cpu.zn_K (ps v : UInt8) : Cpu.zn ps v &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [Cpu.zn, PSFlags.zero, PSFlags.negative, PSFlags.kept]
  split
  · bv_decide
  · split <;> bv_decide

@[simp] theorem Cpu.znClear_K (ps v : UInt8) : Cpu.znClear ps v &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [Cpu.znClear, Cpu.zn_K]
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.kept]; bv_decide

@[simp] theorem PSFlags.clrCNZ_K (ps : UInt8) :
    ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero) &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.kept, PSFlags.carry]; bv_decide
@[simp] theorem PSFlags.clrNZ_K (ps : UInt8) :
    ps &&& ~~~(PSFlags.negative ||| PSFlags.zero) &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.kept]; bv_decide
@[simp] theorem PSFlags.setC_K (ps : UInt8) : (ps ||| PSFlags.carry) &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [PSFlags.kept, PSFlags.carry]; bv_decide
@[simp] theorem PSFlags.setZ_K (ps : UInt8) : (ps ||| PSFlags.zero) &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [PSFlags.kept, PSFlags.zero]; bv_decide
@[simp] theorem PSFlags.setN_K (ps : UInt8) : (ps ||| PSFlags.negative) &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [PSFlags.kept, PSFlags.negative]; bv_decide

/-- If those flags are as they were, the I flag is still set. -/
theorem PSFlags.kept_I {ps ps' : UInt8} (h : ps' &&& PSFlags.kept = ps &&& PSFlags.kept)
    (hI : ps &&& PSFlags.interrupt ≠ 0) : ps' &&& PSFlags.interrupt ≠ 0 := by
  simp only [PSFlags.kept, PSFlags.interrupt] at *; revert h hI; bv_decide

/-- A status byte is its kept flags together with C, Z and N. -/
theorem PSFlags.split (ps : UInt8) : ps = (ps &&& PSFlags.kept) ||| (ps &&& 0x83) := by
  simp only [PSFlags.kept]; bv_decide

/-- Work out one instruction of the bare machine. Pass the facts that pin down the
instruction: the opcode and operand bytes, where the program counter is, and that the I
flag is set. -/
macro "bare_step" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 4000000 }) [Bare.step, Cpu.instr, Prog.bare_bind, Prog.bare_pure, Prog.bare_map, Prog.bare_getRegs,
    Prog.bare_modRegs, Prog.bare_busRead, Prog.bare_busWrite, Prog.bare_quirk, Functor.discard,
    Cpu.setA, Cpu.setX, Cpu.setY, Cpu.setSP, Cpu.setPC, Cpu.setPS, Cpu.setFlags, Cpu.clearFlags, Cpu.checkFlag,
    Cpu.getOpCode, Cpu.dummyRead, Cpu.readByte, Cpu.readWord, Cpu.memoryReadWord, Cpu.push, Cpu.pushWord,
    Cpu.pop, Cpu.popWord, Cpu.readZeroPagePointer, Cpu.indexedAddr, Cpu.pageCrossed, Cpu.fetchOperand, Cpu.getOperandValue,
    Cpu.add, Cpu.cmp, Cpu.shift, Cpu.shiftAddr, Cpu.shiftAcc, Cpu.branchRelative, Cpu.execOp,
    addrModeTable, opTable, AddrMode.isMem, Prog.bare_mapConst, Bare.read_rom, Bare.write_stack, Bare.read_stack,
    Bare.write_ram, Bare.read_ram, Bare.write_4016, Bare.read_4016, Bare.read_4017, Port.tick, Port.strobe, Port.read, -UInt8.toUInt16_sub, -UInt8.toUInt16_add, $fs,*])

end NES
