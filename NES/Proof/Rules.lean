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

/-! ## One byte, two cycles -/

/-- `tax` -/
@[nes_rule] theorem Rule.tax (hop : busByte ram k pc = 0xaa) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (a) (y) (sp) (pc + 1) (Cpu.znClear ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `tay` -/
@[nes_rule] theorem Rule.tay (hop : busByte ram k pc = 0xa8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (a) (sp) (pc + 1) (Cpu.znClear ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `txa` -/
@[nes_rule] theorem Rule.txa (hop : busByte ram k pc = 0x8a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (x) (x) (y) (sp) (pc + 1) (Cpu.znClear ps x) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `tya` -/
@[nes_rule] theorem Rule.tya (hop : busByte ram k pc = 0x98) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (y) (x) (y) (sp) (pc + 1) (Cpu.znClear ps y) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `tsx` -/
@[nes_rule] theorem Rule.tsx (hop : busByte ram k pc = 0xba) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (sp) (y) (sp) (pc + 1) (Cpu.znClear ps sp) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `txs` -/
@[nes_rule] theorem Rule.txs (hop : busByte ram k pc = 0x9a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (x) (pc + 1) (ps) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `inx` -/
@[nes_rule] theorem Rule.inx (hop : busByte ram k pc = 0xe8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x + 1) (y) (sp) (pc + 1) (Cpu.znClear ps (x + 1)) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `iny` -/
@[nes_rule] theorem Rule.iny (hop : busByte ram k pc = 0xc8) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y + 1) (sp) (pc + 1) (Cpu.znClear ps (y + 1)) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `dex` -/
@[nes_rule] theorem Rule.dex (hop : busByte ram k pc = 0xca) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x - 1) (y) (sp) (pc + 1) (Cpu.znClear ps (x - 1)) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `dey` -/
@[nes_rule] theorem Rule.dey (hop : busByte ram k pc = 0x88) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y - 1) (sp) (pc + 1) (Cpu.znClear ps (y - 1)) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `clc` -/
@[nes_rule] theorem Rule.clc (hop : busByte ram k pc = 0x18) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1) (ps &&& ~~~PSFlags.carry) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `sec` -/
@[nes_rule] theorem Rule.sec (hop : busByte ram k pc = 0x38) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1) (ps ||| PSFlags.carry) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `nop` -/
@[nes_rule] theorem Rule.nop (hop : busByte ram k pc = 0xea) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1) (ps) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `lsr a` -/
@[nes_rule] theorem Rule.lsrA (hop : busByte ram k pc = 0x4a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a >>> 1) (x) (y) (sp) (pc + 1) (lsrPS ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `asl a` -/
@[nes_rule] theorem Rule.aslA (hop : busByte ram k pc = 0x0a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a <<< 1) (x) (y) (sp) (pc + 1) (aslPS ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `rol a` -/
@[nes_rule] theorem Rule.rolA (hop : busByte ram k pc = 0x2a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (rolVal ps a) (x) (y) (sp) (pc + 1) (rolPS ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-- `ror a` -/
@[nes_rule] theorem Rule.rorA (hop : busByte ram k pc = 0x6a) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (rorVal ps a) (x) (y) (sp) (pc + 1) (rorPS ps a) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, lsrPS, aslPS, rolPS, rolVal, rorPS, rorVal]

/-! ## Loads, logic, compares and sums -/

/-- `lda #v` -/
@[nes_rule] theorem Rule.ldaImm (hop : busByte ram k pc = 0xa9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B ((busByte ram k (pc + 1))) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `lda zp` -/
@[nes_rule] theorem Rule.ldaZp (hop : busByte ram k pc = 0xa5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (ram[(busByte ram k (pc + 1)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `lda abs` -/
@[nes_rule] theorem Rule.ldaAbs (hop : busByte ram k pc = 0xad) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `lda abs,x` -/
@[nes_rule] theorem Rule.ldaAbsX (hop : busByte ram k pc = 0xbd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `lda abs,y` -/
@[nes_rule] theorem Rule.ldaAbsY (hop : busByte ram k pc = 0xb9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `ldx #v` -/
@[nes_rule] theorem Rule.ldxImm (hop : busByte ram k pc = 0xa2) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) ((busByte ram k (pc + 1))) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `ldx zp` -/
@[nes_rule] theorem Rule.ldxZp (hop : busByte ram k pc = 0xa6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (ram[(busByte ram k (pc + 1)).toNat]!) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `ldx abs` -/
@[nes_rule] theorem Rule.ldxAbs (hop : busByte ram k pc = 0xae) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `ldx abs,y` -/
@[nes_rule] theorem Rule.ldxAbsY (hop : busByte ram k pc = 0xbe) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `ldy #v` -/
@[nes_rule] theorem Rule.ldyImm (hop : busByte ram k pc = 0xa0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) ((busByte ram k (pc + 1))) (sp) (pc + 1 + 1) (Cpu.znClear ps ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `ldy zp` -/
@[nes_rule] theorem Rule.ldyZp (hop : busByte ram k pc = 0xa4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (ram[(busByte ram k (pc + 1)).toNat]!) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `ldy abs` -/
@[nes_rule] theorem Rule.ldyAbs (hop : busByte ram k pc = 0xac) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `ldy abs,x` -/
@[nes_rule] theorem Rule.ldyAbsX (hop : busByte ram k pc = 0xbc) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `ora #v` -/
@[nes_rule] theorem Rule.oraImm (hop : busByte ram k pc = 0x09) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| (busByte ram k (pc + 1))) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| (busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `ora zp` -/
@[nes_rule] theorem Rule.oraZp (hop : busByte ram k pc = 0x05) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| ram[(busByte ram k (pc + 1)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `ora abs` -/
@[nes_rule] theorem Rule.oraAbs (hop : busByte ram k pc = 0x0d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `ora abs,x` -/
@[nes_rule] theorem Rule.oraAbsX (hop : busByte ram k pc = 0x1d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `ora abs,y` -/
@[nes_rule] theorem Rule.oraAbsY (hop : busByte ram k pc = 0x19) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ||| Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `and #v` -/
@[nes_rule] theorem Rule.andImm (hop : busByte ram k pc = 0x29) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& (busByte ram k (pc + 1))) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& (busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `and zp` -/
@[nes_rule] theorem Rule.andZp (hop : busByte ram k pc = 0x25) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& ram[(busByte ram k (pc + 1)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `and abs` -/
@[nes_rule] theorem Rule.andAbs (hop : busByte ram k pc = 0x2d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `and abs,x` -/
@[nes_rule] theorem Rule.andAbsX (hop : busByte ram k pc = 0x3d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `and abs,y` -/
@[nes_rule] theorem Rule.andAbsY (hop : busByte ram k pc = 0x39) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a &&& Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `eor #v` -/
@[nes_rule] theorem Rule.eorImm (hop : busByte ram k pc = 0x49) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ (busByte ram k (pc + 1))) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ (busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `eor zp` -/
@[nes_rule] theorem Rule.eorZp (hop : busByte ram k pc = 0x45) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ ram[(busByte ram k (pc + 1)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `eor abs` -/
@[nes_rule] theorem Rule.eorAbs (hop : busByte ram k pc = 0x4d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `eor abs,x` -/
@[nes_rule] theorem Rule.eorAbsX (hop : busByte ram k pc = 0x5d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `eor abs,y` -/
@[nes_rule] theorem Rule.eorAbsY (hop : busByte ram k pc = 0x59) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.znClear ps (a ^^^ Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `cmp #v` -/
@[nes_rule] theorem Rule.cmpImm (hop : busByte ram k pc = 0xc9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `cmp zp` -/
@[nes_rule] theorem Rule.cmpZp (hop : busByte ram k pc = 0xc5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `cmp abs` -/
@[nes_rule] theorem Rule.cmpAbs (hop : busByte ram k pc = 0xcd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `cmp abs,x` -/
@[nes_rule] theorem Rule.cmpAbsX (hop : busByte ram k pc = 0xdd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `cmp abs,y` -/
@[nes_rule] theorem Rule.cmpAbsY (hop : busByte ram k pc = 0xd9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `cpx #v` -/
@[nes_rule] theorem Rule.cpxImm (hop : busByte ram k pc = 0xe0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps x ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `cpx zp` -/
@[nes_rule] theorem Rule.cpxZp (hop : busByte ram k pc = 0xe4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps x (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `cpx abs` -/
@[nes_rule] theorem Rule.cpxAbs (hop : busByte ram k pc = 0xec) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps x (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `cpy #v` -/
@[nes_rule] theorem Rule.cpyImm (hop : busByte ram k pc = 0xc0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps y ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `cpy zp` -/
@[nes_rule] theorem Rule.cpyZp (hop : busByte ram k pc = 0xc4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps y (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `cpy abs` -/
@[nes_rule] theorem Rule.cpyAbs (hop : busByte ram k pc = 0xcc) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.cmpFlags ps y (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `adc #v` -/
@[nes_rule] theorem Rule.adcImm (hop : busByte ram k pc = 0x69) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((busByte ram k (pc + 1)))) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((busByte ram k (pc + 1)))) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `adc zp` -/
@[nes_rule] theorem Rule.adcZp (hop : busByte ram k pc = 0x65) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (ram[(busByte ram k (pc + 1)).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(busByte ram k (pc + 1)).toNat]!)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `adc abs` -/
@[nes_rule] theorem Rule.adcAbs (hop : busByte ram k pc = 0x6d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `adc abs,x` -/
@[nes_rule] theorem Rule.adcAbsX (hop : busByte ram k pc = 0x7d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `adc abs,y` -/
@[nes_rule] theorem Rule.adcAbsY (hop : busByte ram k pc = 0x79) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `sbc #v` -/
@[nes_rule] theorem Rule.sbcImm (hop : busByte ram k pc = 0xe9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (((busByte ram k (pc + 1))) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (((busByte ram k (pc + 1))) ^^^ 0xFF)) (ram) ((busByte ram k (pc + 1)))
        (port.tick.tick) (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS]

/-- `sbc zp` -/
@[nes_rule] theorem Rule.sbcZp (hop : busByte ram k pc = 0xe5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((ram[(busByte ram k (pc + 1)).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(busByte ram k (pc + 1)).toNat]!) ^^^ 0xFF)) (ram) (ram[(busByte ram k (pc + 1)).toNat]!)
        (port.tick.tick.tick) (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx]

/-- `sbc abs` -/
@[nes_rule] theorem Rule.sbcAbs (hop : busByte ram k pc = 0xed) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3]

/-- `sbc abs,x` -/
@[nes_rule] theorem Rule.sbcAbsX (hop : busByte ram k pc = 0xfd) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-- `sbc abs,y` -/
@[nes_rule] theorem Rule.sbcAbsY (hop : busByte ram k pc = 0xf9) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hr : Mem.canRead ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) port)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1 + 1) (Cpu.adcPS ps a ((Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) ^^^ 0xFF)) (ram) (Mem.rval k ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) ram (busByte ram k (pc + 1 + 1)) port.tick.tick.tick)
        (Mem.rport ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) (busByte ram k (pc + 1 + 1)) port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.rtick ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16)])) := by
  have h3 := Mem.canRead_tick (Mem.canRead_tick (Mem.canRead_tick hr))
  op_rule [hop, h0, h1, h2, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, h3, hnc]

/-! ## Stores -/

/-- `sta zp` -/
@[nes_rule] theorem Rule.staZp (hop : busByte ram k pc = 0x85) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! (busByte ram k (pc + 1)).toNat a) (a)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx]

/-- `sta abs` -/
@[nes_rule] theorem Rule.staAbs (hop : busByte ram k pc = 0x8d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) a ram) (a)
        (Mem.wport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) a port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) a])) := by
  have h3 := Mem.canWrite_tick (Mem.canWrite_tick (Mem.canWrite_tick hw'))
  op_rule [hop, h0, h1, h2, hI, h3]

/-- `sta abs,x` to RAM, no page crossed` -/
@[nes_rule] theorem Rule.staAbsX (hop : busByte ram k pc = 0x9d) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) < 0x2000)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (ram.set! (((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + x.toUInt16) &&& 0x07FF).toNat a) (a)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .W])) := by
  op_rule [hop, h0, h1, h2, hI, hram, hnc]

/-- `sta abs,y` to RAM, no page crossed` -/
@[nes_rule] theorem Rule.staAbsY (hop : busByte ram k pc = 0x99) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) < 0x2000)
    (hnc : ((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0xFF00 = (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (ram.set! (((absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) + y.toUInt16) &&& 0x07FF).toNat a) (a)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .W])) := by
  op_rule [hop, h0, h1, h2, hI, hram, hnc]

/-- `stx zp` -/
@[nes_rule] theorem Rule.stxZp (hop : busByte ram k pc = 0x86) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! (busByte ram k (pc + 1)).toNat x) (x)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx]

/-- `stx abs` -/
@[nes_rule] theorem Rule.stxAbs (hop : busByte ram k pc = 0x8e) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) x ram) (x)
        (Mem.wport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) x port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) x])) := by
  have h3 := Mem.canWrite_tick (Mem.canWrite_tick (Mem.canWrite_tick hw'))
  op_rule [hop, h0, h1, h2, hI, h3]

/-- `sty zp` -/
@[nes_rule] theorem Rule.styZp (hop : busByte ram k pc = 0x84) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! (busByte ram k (pc + 1)).toNat y) (y)
        (port.tick.tick.tick) (hw.run [.R, .R, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx]

/-- `sty abs` -/
@[nes_rule] theorem Rule.styAbs (hop : busByte ram k pc = 0x8c) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hw' : Mem.canWrite (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) port)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1 + 1) (ps) (Mem.wram (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) y ram) (y)
        (Mem.wport (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) y port.tick.tick.tick) (hw.run [.R, .R, .R, Mem.wtick (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) y])) := by
  have h3 := Mem.canWrite_tick (Mem.canWrite_tick (Mem.canWrite_tick hw'))
  op_rule [hop, h0, h1, h2, hI, h3]

/-! ## Zero page indexed by X, and indirect indexed by Y (RAM only) -/

/-- `lda zp,x` -/
@[nes_rule] theorem Rule.ldaZpX (hop : busByte ram k pc = 0xb5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (ram[((busByte ram k (pc + 1)) + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `ldy zp,x` -/
@[nes_rule] theorem Rule.ldyZpX (hop : busByte ram k pc = 0xb4) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (ram[((busByte ram k (pc + 1)) + x).toNat]!) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `ora zp,x` -/
@[nes_rule] theorem Rule.oraZpX (hop : busByte ram k pc = 0x15) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| ram[((busByte ram k (pc + 1)) + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `eor zp,x` -/
@[nes_rule] theorem Rule.eorZpX (hop : busByte ram k pc = 0x55) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ ram[((busByte ram k (pc + 1)) + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `cmp zp,x` -/
@[nes_rule] theorem Rule.cmpZpX (hop : busByte ram k pc = 0xd5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `adc zp,x` -/
@[nes_rule] theorem Rule.adcZpX (hop : busByte ram k pc = 0x75) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (ram[((busByte ram k (pc + 1)) + x).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `sbc zp,x` -/
@[nes_rule] theorem Rule.sbcZpX (hop : busByte ram k pc = 0xf5) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((ram[((busByte ram k (pc + 1)) + x).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[((busByte ram k (pc + 1)) + x).toNat]!) ^^^ 0xFF)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `and zp,x` -/
@[nes_rule] theorem Rule.andZpX (hop : busByte ram k pc = 0x35) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& ram[((busByte ram k (pc + 1)) + x).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[((busByte ram k (pc + 1)) + x).toNat]!)) (ram) (ram[((busByte ram k (pc + 1)) + x).toNat]!)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, mod256_idx]

/-- `sta zp,x` -/
@[nes_rule] theorem Rule.staZpX (hop : busByte ram k pc = 0x95) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! ((busByte ram k (pc + 1)) + x).toNat a) (a)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx, mod256_idx]

/-- `sty zp,x` -/
@[nes_rule] theorem Rule.styZpX (hop : busByte ram k pc = 0x94) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (ps) (ram.set! ((busByte ram k (pc + 1)) + x).toNat y) (y)
        (port.tick.tick.tick.tick) (hw.run [.R, .R, .R, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx, mod256_idx]

/-- `lda (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.ldaIndY (hop : busByte ram k pc = 0xb1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `lda (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.ldaIndYCross (hop : busByte ram k pc = 0xb1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `ora (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.oraIndY (hop : busByte ram k pc = 0x11) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `ora (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.oraIndYCross (hop : busByte ram k pc = 0x11) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ||| ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ||| ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `eor (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.eorIndY (hop : busByte ram k pc = 0x51) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `eor (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.eorIndYCross (hop : busByte ram k pc = 0x51) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a ^^^ ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a ^^^ ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `cmp (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.cmpIndY (hop : busByte ram k pc = 0xd1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `cmp (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.cmpIndYCross (hop : busByte ram k pc = 0xd1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a) (x) (y) (sp) (pc + 1 + 1) (Cpu.cmpFlags ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `adc (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.adcIndY (hop : busByte ram k pc = 0x71) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `adc (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.adcIndYCross (hop : busByte ram k pc = 0x71) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `sbc (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.sbcIndY (hop : busByte ram k pc = 0xf1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `sbc (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.sbcIndYCross (hop : busByte ram k pc = 0xf1) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (Cpu.adcA ps a ((ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (x) (y) (sp) (pc + 1 + 1) (Cpu.adcPS ps a ((ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) ^^^ 0xFF)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- `and (zp),y` from RAM, no page crossed` -/
@[nes_rule] theorem Rule.andIndY (hop : busByte ram k pc = 0x31) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc]

/-- `and (zp),y` from RAM, a page crossed` -/
@[nes_rule] theorem Rule.andIndYCross (hop : busByte ram k pc = 0x31) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hz : ¬ (busByte ram k (pc + 1)) = 0xFF)
    (hram : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) < 0x2000)
    (hnc : ¬ ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0xFF00 : UInt16) = (ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) &&& (0xFF00 : UInt16))
    (hd : ((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) - 256 < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B (a &&& ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!) (x) (y) (sp) (pc + 1 + 1) (Cpu.znClear ps (a &&& ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)) (ram) (ram[(((ram[(busByte ram k (pc + 1)).toNat]!.toUInt16 ||| ram[(busByte ram k (pc + 1)).toNat + 1]!.toUInt16 <<< 8) + y.toUInt16) &&& (0x07FF : UInt16)).toNat]!)
        (port.tick.tick.tick.tick.tick.tick) (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI, Cpu.cmpFlags, Cpu.adcA, Cpu.adcPS, zp_lt, zp_idx, zp1_lt, zp1_idx, hz, hram, hnc, hd]

/-- ROM does not depend on RAM. -/
theorem busByte_rom (ram ram' : ByteArray) (addr : UInt16) (h : addr ≥ 0x8000) :
    busByte ram' k addr = busByte ram k addr := by
  have h' : ¬ addr < 0x2000 := by revert h; bv_decide
  simp [busByte, h']

theorem ByteArray.set!_set! (r : ByteArray) (i : Nat) (v w : UInt8) : (r.set! i v).set! i w = r.set! i w := by
  cases r; simp [ByteArray.set!]

theorem PSFlags.nz_comm : PSFlags.negative ||| PSFlags.zero = PSFlags.zero ||| PSFlags.negative := by decide

/-! ## Stack -/

/-- `pha` -/
@[nes_rule] theorem Rule.pha (hop : busByte ram k pc = 0x48) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y (sp - 1) (pc + 1) ps (ram.set! (0x100 + sp.toNat) a) a port.tick.tick.tick
        (hw.run [.R, .R, .W])) := by
  op_rule [hop, h0, h1, hI]

/-- `pla` -/
@[nes_rule] theorem Rule.pla (hop : busByte ram k pc = 0x68) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B ram[0x100 + (sp + 1).toNat]! x y (sp + 1) (pc + 1) (Cpu.znClear ps ram[0x100 + (sp + 1).toNat]!) ram
        ram[0x100 + (sp + 1).toNat]! port.tick.tick.tick.tick (hw.run [.R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI]

/-! ## Calls, returns, jumps -/

/-- `jsr`: the address of its own last byte goes on the stack, high byte first. -/
@[nes_rule] theorem Rule.jsr (hop : busByte ram k pc = 0x20) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y (sp - 1 - 1) (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ps
        ((ram.set! (0x100 + sp.toNat) ((pc + 1 + 1) >>> 8).toUInt8).set! (0x100 + (sp - 1).toNat) (pc + 1 + 1).toUInt8)
        (busByte ram k (pc + 1 + 1)) port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W, .R])) := by
  op_rule [hop, h0, h1, h2, hI, busByte_rom k ram _ _ h2]

/-- The address `rts` returns to: the two bytes above the stack pointer, plus one. -/
abbrev rtsAddr (ram : ByteArray) (sp : UInt8) : UInt16 :=
  (ram[0x100 + (sp + 1).toNat]!.toUInt16 ||| (ram[0x100 + (sp + 1 + 1).toNat]!.toUInt16 <<< 8)) + 1

/-- `rts` -/
@[nes_rule] theorem Rule.rts (hop : busByte ram k pc = 0x60) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y (sp + 1 + 1) (rtsAddr ram sp) ps ram (busByte ram k (pc + 1))
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .R, .R])) := by
  op_rule [hop, h0, h1, hI]

/-- `jmp abs` -/
@[nes_rule] theorem Rule.jmpAbs (hop : busByte ram k pc = 0x4c) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ps ram
        (busByte ram k (pc + 1 + 1)) port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  op_rule [hop, h0, h1, h2, hI]

/-! ## Read, change, write back (RAM only) -/

/-- `dec abs` on RAM -/
@[nes_rule] theorem Rule.decAbs (hop : busByte ram k pc = 0xce) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1 + 1)
        (Cpu.znClear ps (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port - 1))
        (Mem.wram (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))
          (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port - 1) ram)
        (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port - 1)
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .W, .W])) := by
  op_rule [hop, h0, h1, h2, hI, hram, Mem.rval, Mem.wram, Cpu.znClear, ByteArray.set!_set!]
  rw [PSFlags.nz_comm]

/-- `inc abs` on RAM -/
@[nes_rule] theorem Rule.incAbs (hop : busByte ram k pc = 0xee) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hram : absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)) < 0x2000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1 + 1)
        (Cpu.znClear ps (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port + 1))
        (Mem.wram (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1)))
          (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port + 1) ram)
        (Mem.rval k (absAddr (busByte ram k (pc + 1)) (busByte ram k (pc + 1 + 1))) ram bus port + 1)
        port.tick.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .R, .W, .W])) := by
  op_rule [hop, h0, h1, h2, hI, hram, Mem.rval, Mem.wram, Cpu.znClear, ByteArray.set!_set!]
  rw [PSFlags.nz_comm]

/-- `dec zp` -/
@[nes_rule] theorem Rule.decZp (hop : busByte ram k pc = 0xc6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) (Cpu.znClear ps (ram[(busByte ram k (pc + 1)).toNat]! - 1))
        (ram.set! (busByte ram k (pc + 1)).toNat (ram[(busByte ram k (pc + 1)).toNat]! - 1))
        (ram[(busByte ram k (pc + 1)).toNat]! - 1)
        port.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx, Cpu.znClear, ByteArray.set!_set!]
  rw [PSFlags.nz_comm]

/-- `inc zp` -/
@[nes_rule] theorem Rule.incZp (hop : busByte ram k pc = 0xe6) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) (Cpu.znClear ps (ram[(busByte ram k (pc + 1)).toNat]! + 1))
        (ram.set! (busByte ram k (pc + 1)).toNat (ram[(busByte ram k (pc + 1)).toNat]! + 1))
        (ram[(busByte ram k (pc + 1)).toNat]! + 1)
        port.tick.tick.tick.tick.tick (hw.run [.R, .R, .R, .W, .W])) := by
  op_rule [hop, h0, h1, hI, zp_lt, zp_idx, Cpu.znClear, ByteArray.set!_set!]
  rw [PSFlags.nz_comm]
/-! ## Branches -/

/-- Where a branch at `pc` with offset byte `off` goes when taken. -/
abbrev relTarget (pc : UInt16) (off : UInt8) : UInt16 :=
  pc + 1 + 1 + (if off.toUInt16 &&& 0x80 = 0 then off.toUInt16 else off.toUInt16 ||| 0xFF00)

/-- `bpl`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bpl_taken (hop : busByte ram k pc = 0x10) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative ≠ PSFlags.negative)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bpl`, not taken -/
@[nes_rule] theorem Rule.bpl_not (hop : busByte ram k pc = 0x10) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative = PSFlags.negative)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bmi`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bmi_taken (hop : busByte ram k pc = 0x30) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative = PSFlags.negative)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bmi`, not taken -/
@[nes_rule] theorem Rule.bmi_not (hop : busByte ram k pc = 0x30) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.negative ≠ PSFlags.negative)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bvc`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bvc_taken (hop : busByte ram k pc = 0x50) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow ≠ PSFlags.overflow)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bvc`, not taken -/
@[nes_rule] theorem Rule.bvc_not (hop : busByte ram k pc = 0x50) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow = PSFlags.overflow)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bvs`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bvs_taken (hop : busByte ram k pc = 0x70) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow = PSFlags.overflow)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bvs`, not taken -/
@[nes_rule] theorem Rule.bvs_not (hop : busByte ram k pc = 0x70) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.overflow ≠ PSFlags.overflow)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bcc`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bcc_taken (hop : busByte ram k pc = 0x90) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry ≠ PSFlags.carry)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bcc`, not taken -/
@[nes_rule] theorem Rule.bcc_not (hop : busByte ram k pc = 0x90) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry = PSFlags.carry)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bcs`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bcs_taken (hop : busByte ram k pc = 0xb0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry = PSFlags.carry)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bcs`, not taken -/
@[nes_rule] theorem Rule.bcs_not (hop : busByte ram k pc = 0xb0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.carry ≠ PSFlags.carry)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `bne`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.bne_taken (hop : busByte ram k pc = 0xd0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero ≠ PSFlags.zero)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `bne`, not taken -/
@[nes_rule] theorem Rule.bne_not (hop : busByte ram k pc = 0xd0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero = PSFlags.zero)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-- `beq`, taken, to an address in the page of the next instruction -/
@[nes_rule] theorem Rule.beq_taken (hop : busByte ram k pc = 0xf0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (h2 : pc + 1 + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero = PSFlags.zero)
    (hpg : relTarget pc (busByte ram k (pc + 1)) &&& 0xFF00 = (pc + 1 + 1) &&& 0xFF00)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (relTarget pc (busByte ram k (pc + 1))) ps ram (busByte ram k (pc + 1 + 1))
        port.tick.tick.tick (hw.run [.R, .R, .R])) := by
  unfold relTarget at hpg ⊢
  op_rule [hop, h0, h1, h2, hI, hc, hpg]

/-- `beq`, not taken -/
@[nes_rule] theorem Rule.beq_not (hop : busByte ram k pc = 0xf0) (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000)
    (hc : ps &&& PSFlags.zero ≠ PSFlags.zero)
    (hI : ps &&& PSFlags.interrupt ≠ 0) :
    (B a x y sp pc ps ram bus port hw).step k =
      some (B a x y sp (pc + 1 + 1) ps ram (busByte ram k (pc + 1))
        port.tick.tick (hw.run [.R, .R])) := by
  op_rule [hop, h0, h1, hI, hc]

/-! ## Running an instruction with the rules -/

theorem Trail.run_run (hw : Trail) (xs ys : List Tick) : (hw.run xs).run ys = hw.run (xs ++ ys) :=
  (Trail.run_append hw xs ys).symm

/-- Rewrite `Bare.step` of a machine whose program counter and code bytes are known with
the opcode rule that fits. The facts given must settle the rule's side conditions: the
code bytes (`busByte ram k addr = byte`), the I flag, and for branches which way they go.
The CPU model is never unfolded. -/
macro "step_rules" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { maxSteps := 4000000 }) only [nes_rule, Option.bind_some,
    foldAdd16, foldSub16, foldAnd16, foldOr16, foldShl16, foldShr16, foldToNat16,
    foldAdd8, foldSub8, foldAnd8, foldOr8, foldShl8, foldShr8, foldToNat8,
    UInt16.reduceLE, UInt16.reduceLT, UInt16.reduceGE, reduceToUInt16, reduceToUInt8, reduceEqU16, reduceEqU8,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff,
    Cpu.znClear_I, Cpu.zn_I, shiftPS_I, Cpu.cmpFlags_I, Cpu.adcPS_I, PSFlags.clrC_I, PSFlags.setC_I, Cpu.cmpFlags_Z, PSFlags.zero_ne, lsrPS, aslPS, rolPS, rorPS, Port.tick, Port.strobe, Port.read, Trail.run_run, relTarget, absAddr,
    Mem.canRead_ram, Mem.canRead_rom, Mem.canRead_4016, Mem.canRead_4017, Mem.canWrite_ram, Mem.canWrite_4016, Mem.rval, Mem.rport, Mem.rtick, Mem.wram, Mem.wport, Mem.wtick, rtsAddr,
    ne_eq, not_false_eq_true, true_or, or_true, or_false, false_or, and_true, true_and, ge_iff_le,
    ite_true, ite_false, reduceCtorEq,
    ByteArray.size_set!, ByteArray.getElem!_set!_self, ByteArray.getElem!_set!_ne, Nat.reduceEqDiff,
    UInt8.sub_add_cancel, UInt8.add_sub_cancel, Cpu.znClear_Z, not_true_eq_false,
    List.cons_append, List.nil_append, $fs,*])

end NES
