import NES.Console
import Std.Do
import Std.Tactic.Do
open Std.Do
set_option linter.deprecated false

/-! # Claims about the console as triples

The console model is one concrete machine. A claim about many consoles at once is a
triple `⦃P⦄ prog ⦃⇓ _ => Q⦄` over it: from every console satisfying `P`, `prog` ends in one
satisfying `Q`. This file starts with the first fact of that kind that everything else
needs: running the PPU never changes the console's RAM. -/

namespace NES

/-- The console's RAM is exactly `r`. -/
abbrev RamIs (r : ByteArray) : Assertion (.arg Console .pure) := fun s => ⌜s.mem.internalRam = r⌝

theorem repeatM_spec (n : Nat) (f : M Unit) (I : Assertion (.arg Console .pure))
    (h : ⦃I⦄ f ⦃⇓ _ => I⦄) : ⦃I⦄ NES.repeatM n f ⦃⇓ _ => I⦄ := by
  induction n with
  | zero => unfold NES.repeatM; mvcgen
  | succ n ih => unfold NES.repeatM; mvcgen [h, ih]

theorem exec_ram (r : ByteArray) : ⦃RamIs r⦄ Ppu.exec ⦃⇓ _ => RamIs r⦄ := by
  mvcgen [Ppu.exec, modPpu, getPpu, getCfg, Cpu.clearNmiFlag, Cpu.setNmiFlag, modCpu, Ppu.processScanlineFirstCycle]
  all_goals (try simp_all)
  all_goals mvcgen [modPpu, getPpu, getCfg, modCtl, Cpu.clearNmiFlag, modCpu, Ppu.updateInputState]
  all_goals (try simp_all)

theorem body_ram (r : ByteArray) : ⦃RamIs r⦄ (do Ppu.exec; modPpu fun p => { p with masterClock := p.masterClock + 4 } : M Unit) ⦃⇓ _ => RamIs r⦄ := by
  mvcgen [exec_ram, modPpu]
  all_goals (simp_all +zetaDelta)

theorem run_ram (r : ByteArray) (t : UInt64) : ⦃RamIs r⦄ Ppu.run t ⦃⇓ _ => RamIs r⦄ := by
  unfold Ppu.run
  have h := fun n => repeatM_spec n _ (RamIs r) (body_ram r)
  mvcgen [getPpu, h]

end NES
