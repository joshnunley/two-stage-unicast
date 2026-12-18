# Checking the proof

## Rebuild

Use Bash, Git, elan, a SHA-256 utility and enough space for Lean and Mathlib. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its transitive dependencies. The [wrapper](scripts/verify.sh) verifies [source hashes](evidence/lean.sha256) before running [lean/check.sh](lean/check.sh). Use the wrapper for verification. A plain `lake build` does not run these checks.

The [saved log](evidence/lean.log) was produced with `bash scripts/verify.sh --env` on arm64 macOS. That option uses an existing matching compiler and Mathlib environment via PATH and LEAN_PATH. The script compiles all 29 local modules in a fresh temporary directory. Warnings fail the build. It checks each requested axiom report in order. The permitted dependencies are `propext`, `Classical.choice`, `Quot.sound` or none. There are 135 reports. Rebuilding checks the proofs. A log alone cannot establish correctness.

## Audit the statements

* [Layers.lean](lean/Layers.lean) has an arbitrary alphabet at each position. Inputs range over the whole product. The first senders see only their own rows, each relay sees its own incoming tuple and each decoder sees only its relay messages. The code is a family of functions, with no algebraic structure required.
* [Routes.lean](lean/Routes.lean) specifies a routing by nonnegative amounts for each source, sink and relay. Link capacities are separate. [Duality.lean](lean/Duality.lean) derives existence from price inequalities by convex separation. No optimization oracle is used.
* [Main.lean](lean/Main.lean) proves `TwoStage.two_stage_routing`. [Converse.lean](lean/Converse.lean) proves `TwoStage.strong_converse`. The latter chooses its constant before the block length, alphabets or attempted code. [Probability.lean](lean/Probability.lean) defines success as the fraction of all possible inputs decoded correctly at every sink. It proves the finite bound used in the strong converse.
* [Sharp.lean](lean/Sharp.lean) proves `TwoStage.sharp` for positive success and `TwoStage.sharp_bound` including zero. [Augment.lean](lean/Augment.lean) defines the common routing with simultaneous row and column loss budgets. [JointGap.lean](lean/JointGap.lean) gives the entropy bound on a uniform finite sample space. [Noise.lean](lean/Noise.lean) specifies the allowances it uses.
* The model assumes finite nonempty alphabets and a nonempty relay layer for the exact and fixed-rate results. Singleton alphabets represent absent transmissions. The noisy-link reduction and information inequalities in Sections 10–12, the translation to synchronous physical schedules with storage and the remarks on sharpness, advice, rounding and randomization in the paper are outside Lean.

## Examples, integrity and paper

```sh
python3 scripts/examples.py
shasum -a 256 -c evidence/artifacts.sha256
```

Use Python 3.9+ for the examples. The [example log](evidence/examples.log) records five finite checks, independent of the formal proof. The noisy-link test enumerates 262,144 tables, checks reconstruction on all good tables and verifies the exact joint laws of the two reads. On systems with GNU tools use `sha256sum -c` in place of `shasum -a 256 -c`.

For the PDF use Python 3.11 or newer with [the listed packages](paper/requirements.txt), Pandoc 3 and TeX Live including TikZ. Run `python3 paper/render.py`. Metadata and typesetting can vary across machines. Verify the distributed PDF before rebuilding.
