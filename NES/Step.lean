import NES.Refine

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
  | takeNmi g ih => intro b; simp [Prog.bind, Prog.bare, ih]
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
    b.read k a = some (busByte b.ram k a, { b with bus := busByte b.ram k a, port := b.port.tick }) := by
  simp [Bare.read, hI, ha]

/-- A read of RAM. -/
theorem Bare.read_ram (k) (b : Bare) (a : UInt16) (ha : a < 0x2000) (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.read k a = some (b.ram[(a &&& 0x07FF).toNat]!,
      { b with bus := b.ram[(a &&& 0x07FF).toNat]!, port := b.port.tick }) := by
  simp [Bare.read, hI, ha, busByte]

/-- A write to RAM. -/
theorem Bare.write_ram (b : Bare) (a : UInt16) (v : UInt8) (ha : a < 0x2000)
    (hI : b.regs.ps &&& PSFlags.interrupt ≠ 0) :
    b.write a v = some { b with ram := b.ram.set! (a &&& 0x07FF).toNat v, bus := v, port := b.port.tick } := by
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

/-- Work out one instruction of the bare machine. Pass the facts that pin down the
instruction: the opcode and operand bytes, where the program counter is, and that the I
flag is set. -/
macro "bare_step" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 4000000 }) [Bare.step, Cpu.instr, Prog.bare_bind, Prog.bare_pure, Prog.bare_map, Prog.bare_getRegs,
    Prog.bare_modRegs, Prog.bare_busRead, Prog.bare_busWrite, Prog.bare_quirk, Functor.discard,
    Cpu.setA, Cpu.setX, Cpu.setY, Cpu.setSP, Cpu.setPC, Cpu.setPS, Cpu.setFlags, Cpu.clearFlags, Cpu.checkFlag,
    Cpu.getOpCode, Cpu.dummyRead, Cpu.readByte, Cpu.readWord, Cpu.memoryReadWord, Cpu.push, Cpu.pushWord,
    Cpu.pop, Cpu.popWord, Cpu.readZeroPagePointer, Cpu.indexedAddr, Cpu.fetchOperand, Cpu.getOperandValue,
    Cpu.add, Cpu.cmp, Cpu.shift, Cpu.shiftAddr, Cpu.shiftAcc, Cpu.branchRelative, Cpu.execOp,
    addrModeTable, opTable, AddrMode.isMem, $fs,*])

end NES
