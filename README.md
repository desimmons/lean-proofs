# lean-proofs

Checks of published proofs. For each paper, the proofs are validated by hand,
errors are corrected, and the corrected argument is formalized in Lean 4 with
Mathlib.

## Contents

| Directory | Paper | Report |
|---|---|---|
| [`MimoAfScaling_SimmonsCoonWarsi/`](MimoAfScaling_SimmonsCoonWarsi/) | Simmons, Coon, Warsi, *Capacity and Power Scaling Laws for Finite Antenna MIMO Amplify-and-Forward Relay Networks*, IEEE Trans. Inf. Theory, 2016 ([arXiv:1508.01773](https://arxiv.org/abs/1508.01773)) | [`MimoAfScaling_SimmonsCoonWarsi/README.md`](MimoAfScaling_SimmonsCoonWarsi/README.md) |

Each report lists the errors found, gives corrected proofs, and says which parts
are machine-checked and which rely on results that Mathlib does not yet have.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
./setup.sh
```

The script sets `lean-toolchain` to the version current Mathlib uses, fetches
Mathlib and its prebuilt cache, and runs `lake build`. To rebuild after that,
run `lake build`.

The proofs contain no `sorry`. Every theorem depends only on Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
