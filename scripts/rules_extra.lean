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
