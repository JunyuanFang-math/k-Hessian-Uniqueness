# Uniqueness for the real k-Hessian equation with measure data

This repository contains the Lean 4 formalization for the current paper. The [verification plan](lean/PLAN.md) matches each result with its Lean declaration, lists the hypotheses and indicates where the formal proof uses a different argument. The [proof guide](lean/README.md) explains how the modules fit together.

| Result | Where to start |
|---|---|
| Local Hessian measures and approximation | [Local estimates](lean/ESTIMATES.md) and [approximation](lean/APPROXIMATION.md) |
| Lemma 3.1, proportionality | [Proof guide](lean/LEMMA-3-1.md) and [Lean statement](lean/Hessian/RegLemma.lean) |
| Theorem 1.1 and Corollary 1.2 | [Section 4](lean/SECTION-4.md) and [maximum inequality and comparison](lean/Hessian/MaximumAll.lean) |
| Theorem 1.3 | [Stability](lean/STABILITY.md), [existence](lean/EXISTENCE.md) and [theorem statements](lean/ExistenceResults.lean) |
| Subsection 5.2, characterizations in terms of truncations and capacity | [Proposition 5.3 and Corollary 5.4](lean/AuditTruncations.lean) |

The paper and build products are kept separately. The Lean files retain some earlier numbering. In particular, the direct Liouville proof corresponds to the current Lemma 4.3.

## Reproduce the checks

Use Git, Bash, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). From the root of this repository, install the pinned Lean toolchain and prepare mathlib.

```bash
cd lean
elan toolchain install leanprover/lean4:v4.36.0
git clone https://github.com/leanprover-community/mathlib4.git .mathlib
(
  cd .mathlib
  git checkout --detach 5198cccbd08903b21c25f2438420d2548117b13c
  lake exe cache get
)
./check --version
./verify
```

If you already have a built mathlib checkout at this commit, set `MATHLIB_ROOT` to its absolute path and skip the clone and cache steps. For a custom toolchain location, set `LEAN_BIN` to the directory containing `lean` and `leanchecker`.

The [full check](lean/verify) builds the local modules from source, runs the five audits and replays the proof modules in the Lean kernel. After a successful run, the compiled objects remain in `lean/.build/`. From `lean/`, use `./verify-stability`, `./verify-existence` or `./verify-section-five` to repeat a focused check against the recorded dependencies.

## Verification records

The [reference update](lean/reference-update.log) records the checks of the revised core modules and equation (3.13). The [Subsection 5.2 record](lean/section-five-current.log) includes SHA-256 hashes of all 387 Lean sources. To compare the files to that record on macOS, run the following from `lean/`.

```bash
grep -E '^[[:xdigit:]]{64}  .*\.lean$' section-five-current.log | shasum -a 256 -c -
```

Other logs document earlier versions. The audits check axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. Each formal result retains the hypotheses in its Lean statement. The correspondence with the written mathematics requires separate review.
