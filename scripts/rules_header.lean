import NES.Proof.Step
import NES.Proof.RuleAttr

/-! # One rule per opcode

`bare_step` works out an instruction by unfolding the CPU model, which takes seconds.
Here each opcode is worked out once, for any bare machine: `Rule.ldaAbs` says what
`lda abs` does to registers, RAM, the bus, the ports and the hardware trail, given only
that the opcode byte is at the program counter. `step_rules` then runs an instruction by
rewriting with the rule that fits, and never unfolds the CPU model.

A rule that reads or writes an address it does not know is stated with `Mem.rval`,
`Mem.wram` and friends: what a read returns and what an access does to the ports, for
RAM, ROM and the controller ports alike. They compute once the address is a number.

A rule's side conditions are settled by `simp` itself, and there a rewrite that holds by
computation alone is not accepted unless it carries a proof. That is why `step_rules`
folds literals with the simprocs of `NES/Proof/RuleAttr.lean` and not the built-in ones, and
why the conditions are stated with plain comparisons or with predicates that have
introduction lemmas (`Mem.canRead_ram`, ...) rather than definitions to unfold.

This file is written by `scripts/gen_rules.py`; change the script or the two fragments
next to it, not this file. -/

namespace NES

/-- A bare machine, field by field, with the controller ports as one value. -/
abbrev Bare.B (a x y sp : UInt8) (pc : UInt16) (ps : UInt8) (ram : ByteArray) (bus : UInt8)
    (port : Port) (hw : Trail) : Bare :=
  { regs := { a, x, y, sp, pc, ps }, ram, bus, port, hw }

open Bare (B)

/-! ## Bus accesses at an address not yet known -/

theorem Port.tick_idle (p : Port) (h : p.pending = none) : p.tick = p := by
  simp [Port.tick, h]

/-- The address in a two-byte operand. -/
abbrev absAddr (lo hi : UInt8) : UInt16 := hi.toUInt16 <<< 8 ||| lo.toUInt16

namespace Mem

/-- The bare machine can read `addr`: RAM, ROM, or a controller port with no write to
$4016 on its way. -/
def canRead (addr : UInt16) (port : Port) : Prop :=
  addr < 0x2000 ∨ addr ≥ 0x8000 ∨ ((addr = 0x4016 ∨ addr = 0x4017) ∧ port.pending = none)

/-- What a read of `addr` returns. `bus` is the value on the bus before it. -/
def rval (k : Cartridge) (addr : UInt16) (ram : ByteArray) (bus : UInt8) (port : Port) : UInt8 :=
  if addr < 0x2000 then ram[(addr &&& 0x07FF).toNat]!
  else if addr ≥ 0x8000 then busByte ram k addr
  else (port.tick.read addr bus).1

/-- The ports after a read of `addr`. -/
def rport (addr : UInt16) (bus : UInt8) (port : Port) : Port :=
  if addr < 0x2000 ∨ addr ≥ 0x8000 then port.tick else (port.tick.read addr bus).2

/-- The bus cycle of a read of `addr`. -/
def rtick (addr : UInt16) : Tick := if addr < 0x2000 ∨ addr ≥ 0x8000 then .R else .P

/-- The bare machine can write `addr`: RAM, or $4016 with no earlier write on its way. -/
def canWrite (addr : UInt16) (port : Port) : Prop :=
  addr < 0x2000 ∨ (addr = 0x4016 ∧ port.pending = none)

/-- RAM after a write of `v` to `addr`. -/
def wram (addr : UInt16) (v : UInt8) (ram : ByteArray) : ByteArray :=
  if addr < 0x2000 then ram.set! (addr &&& 0x07FF).toNat v else ram

/-- The ports after a write of `v` to `addr`. -/
def wport (addr : UInt16) (v : UInt8) (port : Port) : Port :=
  if addr < 0x2000 then port.tick else { port.tick with pending := some (v, false) }

/-- The bus cycle of a write of `v` to `addr`. -/
def wtick (addr : UInt16) (v : UInt8) : Tick := if addr < 0x2000 then .W else .S v

theorem canRead_ram {addr : UInt16} (port : Port) (h : addr < 0x2000) : canRead addr port := .inl h
theorem canRead_rom {addr : UInt16} (port : Port) (h : addr ≥ 0x8000) : canRead addr port := .inr (.inl h)
theorem canRead_4016 {port : Port} (h : port.pending = none) : canRead 0x4016 port := .inr (.inr ⟨.inl rfl, h⟩)
theorem canRead_4017 {port : Port} (h : port.pending = none) : canRead 0x4017 port := .inr (.inr ⟨.inr rfl, h⟩)
theorem canWrite_ram {addr : UInt16} (port : Port) (h : addr < 0x2000) : canWrite addr port := .inl h
theorem canWrite_4016 {port : Port} (h : port.pending = none) : canWrite 0x4016 port := .inr ⟨rfl, h⟩

theorem canRead_tick {addr : UInt16} {port : Port} (h : canRead addr port) : canRead addr port.tick := by
  rcases h with h | h | ⟨h, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h, by rw [Port.tick_idle port hp]; exact hp⟩)

theorem canWrite_tick {addr : UInt16} {port : Port} (h : canWrite addr port) : canWrite addr port.tick := by
  rcases h with h | ⟨h, hp⟩
  · exact .inl h
  · exact .inr ⟨h, by rw [Port.tick_idle port hp]; exact hp⟩

end Mem

variable (k : Cartridge) (a x y sp : UInt8) (pc : UInt16) (ps : UInt8) (ram : ByteArray) (bus : UInt8)
  (port : Port) (hw : Trail)

/-- A read the bare machine can make. -/
theorem Bare.read_can (addr : UInt16) (hI : ps &&& PSFlags.interrupt ≠ 0) (hr : Mem.canRead addr port) :
    (B a x y sp pc ps ram bus port hw).read k addr =
      some (Mem.rval k addr ram bus port,
        B a x y sp pc ps ram (Mem.rval k addr ram bus port) (Mem.rport addr bus port) (hw.tick (Mem.rtick addr))) := by
  rcases hr with h | h | ⟨h, hp⟩
  · simp [Bare.read, hI, h, Mem.rval, Mem.rport, Mem.rtick, busByte, Trail.rd]
  · have h' : ¬ addr < 0x2000 := by revert h; bv_decide
    simp [Bare.read, hI, h, h', Mem.rval, Mem.rport, Mem.rtick, Trail.rd]
  · have ht := Port.tick_idle port hp
    rcases h with rfl | rfl <;> simp [Bare.read, hI, hp, ht, Mem.rval, Mem.rport, Mem.rtick, Trail.rdPort]

/-- A write the bare machine can make. -/
theorem Bare.write_can (addr : UInt16) (v : UInt8) (hI : ps &&& PSFlags.interrupt ≠ 0)
    (hc : Mem.canWrite addr port) :
    (B a x y sp pc ps ram bus port hw).write addr v =
      some (B a x y sp pc ps (Mem.wram addr v ram) v (Mem.wport addr v port) (hw.tick (Mem.wtick addr v))) := by
  rcases hc with h | ⟨rfl, hp⟩
  · simp [Bare.write, hI, h, Mem.wram, Mem.wport, Mem.wtick, Trail.wr]
  · have ht := Port.tick_idle port hp
    simp [Bare.write, hI, hp, ht, Mem.wram, Mem.wport, Mem.wtick, Trail.wrPort]

/-! ## Small facts the rules need -/

theorem zp_lt (v : UInt8) : v.toUInt16 < 0x2000 := by
  rw [UInt16.lt_iff_toNat_lt]; simp; have := v.toNat_lt; omega

theorem zp_idx (v : UInt8) : v.toNat &&& 2047 = v.toNat := by
  have h : v.toNat &&& 2047 = v.toNat % 2048 := Nat.and_two_pow_sub_one_eq_mod v.toNat 11
  have := v.toNat_lt; omega

theorem mod256_idx (n : Nat) : n % 256 &&& 2047 = n % 256 := by
  have h : n % 256 < 2 ^ 11 := by omega
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem zp1_lt (v : UInt8) : v.toUInt16 + 1 < 0x2000 := by
  rw [UInt16.lt_iff_toNat_lt]; simp; have := v.toNat_lt; omega

theorem zp1_idx (v : UInt8) : (v.toNat + 1) % 65536 &&& 2047 = v.toNat + 1 := by
  have h : (v.toNat + 1) % 65536 &&& 2047 = (v.toNat + 1) % 65536 % 2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  have := v.toNat_lt; omega

/-- The status byte after a compare of `reg` with `value`: C, Z and N from the
comparison, the rest kept. -/
def Cpu.cmpFlags (ps reg value : UInt8) : UInt8 :=
  let ps := ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero)
  let ps := if reg >= value then ps ||| PSFlags.carry else ps
  let ps := if reg == value then ps ||| PSFlags.zero else ps
  if (reg - value) &&& 0x80 == 0x80 then ps ||| PSFlags.negative else ps

@[simp] theorem Cpu.cmpFlags_I (ps r v : UInt8) : Cpu.cmpFlags ps r v &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [Cpu.cmpFlags, PSFlags.interrupt, PSFlags.zero, PSFlags.negative, PSFlags.carry]
  repeat' split
  all_goals bv_decide
@[simp] theorem Cpu.cmpFlags_K (ps r v : UInt8) : Cpu.cmpFlags ps r v &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [Cpu.cmpFlags, PSFlags.kept, PSFlags.zero, PSFlags.negative, PSFlags.carry]
  repeat' split
  all_goals bv_decide
/-- After a compare, Z says whether the two were equal. -/
theorem Cpu.cmpFlags_Z (ps r v : UInt8) :
    Cpu.cmpFlags ps r v &&& PSFlags.zero = if r = v then PSFlags.zero else 0 := by
  simp only [Cpu.cmpFlags, PSFlags.zero, PSFlags.negative, PSFlags.carry, beq_iff_eq]
  repeat' split
  all_goals first | bv_decide | (simp_all; done) | (exfalso; simp_all; done)

theorem PSFlags.zero_ne : (0 = PSFlags.zero) = False := by decide
theorem PSFlags.negative_ne : (0 = PSFlags.negative) = False := by decide
theorem PSFlags.carry_ne : (0 = PSFlags.carry) = False := by decide

theorem PSFlags.clrC_I (ps : UInt8) : ps &&& ~~~PSFlags.carry &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [PSFlags.interrupt, PSFlags.carry]; bv_decide

theorem PSFlags.clrC_C (ps : UInt8) : ps &&& ~~~PSFlags.carry &&& PSFlags.carry = 0 := by
  simp only [PSFlags.carry]; bv_decide

/-- After a compare, N is the top bit of the difference. Not in `step_rules`' own set: hand
it over where a branch on N follows a compare. -/
theorem Cpu.cmpFlags_N (ps r v : UInt8) :
    Cpu.cmpFlags ps r v &&& PSFlags.negative = if (r - v) &&& 0x80 = 0x80 then PSFlags.negative else 0 := by
  simp only [Cpu.cmpFlags, PSFlags.zero, PSFlags.negative, PSFlags.carry, beq_iff_eq]
  repeat' split
  all_goals first | bv_decide | (simp_all; done) | (exfalso; simp_all; done)

/-- After a load, N is the top bit of the value. -/
theorem Cpu.znClear_N (ps v : UInt8) :
    Cpu.znClear ps v &&& PSFlags.negative = if v &&& 0x80 = 0x80 then PSFlags.negative else 0 := by
  simp only [Cpu.znClear, Cpu.zn, PSFlags.zero, PSFlags.negative, beq_iff_eq, bne_iff_ne, ne_eq]
  repeat' split
  all_goals first | bv_decide | (simp_all; done) | (exfalso; simp_all; done)

/-- The accumulator after `adc` of `v` (and after `sbc` of `v ^^^ 0xFF`). -/
def Cpu.adcA (ps a v : UInt8) : UInt8 :=
  (a.toUInt16 + v.toUInt16 + (ps &&& PSFlags.carry).toUInt16).toUInt8

/-- The status byte after `adc` of `v`. -/
def Cpu.adcPS (ps a v : UInt8) : UInt8 :=
  let result : UInt16 := a.toUInt16 + v.toUInt16 + (ps &&& PSFlags.carry).toUInt16
  let r := result.toUInt8
  let p := ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.overflow ||| PSFlags.zero)
  let p := if ~~~(a ^^^ v) &&& (a ^^^ r) &&& 0x80 != 0 then p ||| PSFlags.overflow else p
  let p := if result > 0xFF then p ||| PSFlags.carry else p
  Cpu.zn p r

@[simp] theorem Cpu.adcPS_I (ps a v : UInt8) : Cpu.adcPS ps a v &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [Cpu.adcPS, Cpu.zn_I]
  simp only [PSFlags.interrupt, PSFlags.zero, PSFlags.negative, PSFlags.carry, PSFlags.overflow]
  repeat' split
  all_goals bv_decide

/-- After `adc` the carry says whether the sum passed 255. -/
theorem Cpu.adcPS_C (ps a v : UInt8) :
    Cpu.adcPS ps a v &&& PSFlags.carry =
      if a.toUInt16 + v.toUInt16 + (ps &&& PSFlags.carry).toUInt16 > 0xFF then PSFlags.carry else 0 := by
  simp only [Cpu.adcPS, Cpu.zn_C]
  simp only [PSFlags.zero, PSFlags.negative, PSFlags.carry, PSFlags.overflow]
  repeat' split
  all_goals bv_decide

/-- The status byte after a shift that moved `out ≠ 0` into the carry and left `r`. -/
def shiftPS (ps out r : UInt8) : UInt8 :=
  Cpu.znClear (Cpu.zn (if out = 0 then ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero)
    else ps &&& ~~~(PSFlags.carry ||| PSFlags.negative ||| PSFlags.zero) ||| PSFlags.carry) r) r

/-- The status byte after `lsr a`. -/
def lsrPS (ps a : UInt8) : UInt8 := shiftPS ps (a &&& 1) (a >>> 1)
/-- The status byte after `asl a`. -/
def aslPS (ps a : UInt8) : UInt8 := shiftPS ps (a &&& 128) (a <<< 1)
/-- What `rol a` leaves in A. -/
def rolVal (ps a : UInt8) : UInt8 := a <<< 1 ||| if ps &&& PSFlags.carry = 0 then 0 else 1
/-- The status byte after `rol a`. -/
def rolPS (ps a : UInt8) : UInt8 := shiftPS ps (a &&& 128) (rolVal ps a)
/-- What `ror a` leaves in A. -/
def rorVal (ps a : UInt8) : UInt8 := a >>> 1 ||| if ps &&& PSFlags.carry = 0 then 0 else 128
/-- The status byte after `ror a`. -/
def rorPS (ps a : UInt8) : UInt8 := shiftPS ps (a &&& 1) (rorVal ps a)

@[simp] theorem shiftPS_I (ps o r : UInt8) : shiftPS ps o r &&& PSFlags.interrupt = ps &&& PSFlags.interrupt := by
  simp only [shiftPS, Cpu.znClear_I, Cpu.zn_I]; split <;> simp
@[simp] theorem shiftPS_K (ps o r : UInt8) : shiftPS ps o r &&& PSFlags.kept = ps &&& PSFlags.kept := by
  simp only [shiftPS, Cpu.znClear_K, Cpu.zn_K]; split <;> simp
/-- After a shift the carry is the bit shifted out. -/
@[simp] theorem shiftPS_C (ps o r : UInt8) :
    shiftPS ps o r &&& PSFlags.carry = if o = 0 then 0 else PSFlags.carry := by
  simp only [shiftPS, Cpu.znClear_C, Cpu.zn_C]; split <;> simp

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Unfold the CPU model for one instruction. Only the opcode rules use this. -/
macro "op_rule" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 4000000 }) [Bare.step, Cpu.instr, Prog.bare_bind, Prog.bare_pure, Prog.bare_map, Prog.bare_getRegs,
    Prog.bare_modRegs, Prog.bare_busRead, Prog.bare_busWrite, Prog.bare_quirk, Functor.discard,
    Cpu.setA, Cpu.setX, Cpu.setY, Cpu.setSP, Cpu.setPC, Cpu.setPS, Cpu.setFlags, Cpu.clearFlags, Cpu.checkFlag,
    Cpu.getOpCode, Cpu.dummyRead, Cpu.readByte, Cpu.readWord, Cpu.memoryReadWord, Cpu.push, Cpu.pushWord,
    Cpu.pop, Cpu.popWord, Cpu.readZeroPagePointer, Cpu.indexedAddr, Cpu.pageCrossed, Cpu.fetchOperand, Cpu.getOperandValue,
    Cpu.add, Cpu.cmp, Cpu.shift, Cpu.shiftAddr, Cpu.shiftAcc, Cpu.branchRelative, Cpu.execOp,
    addrModeTable, opTable, AddrMode.isMem, Prog.bare_mapConst, Bare.read_rom, Bare.write_stack, Bare.read_stack,
    Bare.write_ram, Bare.read_ram, Bare.read_can, Bare.write_can,
    -UInt8.toUInt16_sub, -UInt8.toUInt16_add, Trail.run, Trail.rd, Trail.wr, absAddr, shiftPS, $fs,*])

/-! ## The rules

Every rule asks for the opcode byte at the program counter, that the instruction's bytes
are in ROM, and that the I flag is set. Operand bytes appear in the result as
`busByte ram k (pc + 1)` and `busByte ram k (pc + 1 + 1)`. -/
