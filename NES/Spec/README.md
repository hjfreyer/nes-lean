# `NES/Spec/`: the console model

This directory is the trusted part of nes-lean. It holds one complete model of the
console's behaviour, written to be the closest match to Mesen and not to be convenient
for proofs:

- `State.lean`: the state of every component, and the monads the model runs in.
- `Cartridge.lean`, `Ppu.lean`, `Apu.lean`, `OpTable.lean`, `Prog.lean`, `Cpu.lean`: the
  components, following Mesen's `Core/NES` file for file.
- `Console.lean`: power-on, reset, running a frame, playing a list of inputs, and the
  states a run passes through instruction by instruction (`playStates`).

It is exactly what `nes-replay` runs when the model is compared with Mesen, and it is
the only part of nes-lean that a theorem about a game needs to be *stated*. A project
that proves things about a cartridge states them on `NES.Console` and imports nothing
from `NES/Proof/` in its own specification.

## Why changes here are high risk

Lean's kernel checks that proofs follow from definitions. It cannot check that a
definition here says what the hardware does. A wrong line in the model makes every
theorem stated on it a theorem about some other machine, and no proof will notice.

- A change to the behaviour of any function here changes the meaning of every theorem
  downstream. It must be justified against Mesen's source (`third_party/Mesen2`) and
  re-checked with the comparison scripts in `scripts/` (see the README).
- Parts the comparison has not exercised are ported by reading only: unofficial opcodes,
  DMC DMA, APU IRQs, sprite overflow, CHR RAM, and the non-default `Config` options.
  Treat a theorem that depends on them with that in mind.
- The model's scope is itself an assumption: NTSC NES-001, two standard pads, NROM.

## Rules for this directory

- Definitions only. No `theorem`, `sorry`, `axiom`, `opaque`, `unsafe`, `partial`,
  `implemented_by` or `extern`.
- No import from `NES/Proof/`. Files here import each other and Lean's own libraries.
- No change made to ease a proof. If the model is awkward to reason about, build a more
  convenient machine in `NES/Proof/` and prove that the console follows it.

`scripts/check_layering.py` checks the first two rules and runs in CI.
