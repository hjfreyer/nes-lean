# Risk classification for `NES/Proof/` (machines for proving, bridges, tools)

Everything in nes-lean that is not the console model:

- Machines that are convenient to prove things on: the bare machine (`Bare.lean`,
  `Refine.lean`) and the timing-free machine (`Soft.lean`).
- The theorems that carry a statement about one of those over to the console model
  (`Refine.lean`, `Exact.lean`, `Trail.lean`, `SoftRun.lean`, `Follow.lean`, `Bus.lean`).
- Tools built on them: the opcode rules and `step_rules`, the blind checker, the
  analyser and its soundness proof.

## Why changes here are low risk

- **One-way dependency.** Nothing in `NES/Spec/` imports this directory, so nothing here
  can change what the model means.
- **The kernel checks it.** A lemma here is only as good as its proof, and Lean checks
  the proof. A wrong lemma does not build.

A machine defined here is *not* trusted. A theorem stated on the bare machine or the
timing-free machine says something about the console only through a bridge theorem that
is itself proved here. Where a bridge is missing, say so next to the machine: as of this
writing the console is proved to follow the timing-free machine instruction by
instruction (`Prog.run_soft`), but not yet that its NMIs arrive only where that machine
allows one.

## Rules for this directory

- No `sorry`, `axiom`, `opaque`, `unsafe`, `implemented_by` or `extern`. A lemma that is
  not proved yet is a hypothesis of the theorem that needs it. One exception predates
  this rule: `Partial.frameAny_sound` in `Partial.lean`, which nothing proved rests on.
- `native_decide` and `bv_decide` trust the Lean compiler as well as the kernel. Use them
  where an evaluation is the proof, and expect `#print axioms` of anything downstream to
  list `Lean.ofReduceBool` and `Lean.trustCompiler`.
