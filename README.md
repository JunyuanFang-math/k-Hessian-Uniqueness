# Uniqueness for the k-Hessian equation with measure data

**Junyuan Fang and Nguyen Cong Phuc**<br>
Department of Mathematics, Louisiana State University

## Overview

We study the uniqueness of solutions to the Dirichlet problem for the real $k$-Hessian equation

```math
\begin{cases}
\mu_k[u]=\mu & \text{in }\Omega,\\[2pt]
u=\varphi & \text{on }\partial\Omega,
\end{cases}
```

where $\Omega\subset\mathbb{R}^n$ is a bounded open set, $\mu$ is a nonnegative Radon measure and $\varphi\in C(\partial\Omega)$.

In the difficult range $2\le k\le n/2$, Trudinger and Wang established [existence](https://maths-people.anu.edu.au/~wang/publications/1-Hessian-Measure2.pdf#page=22) and [uniqueness](https://maths-people.anu.edu.au/~wang/publications/2-Hessian-Measure3.pdf#page=17) results under suitable assumptions on the domain and the measure data. However, uniqueness for general nonnegative Radon measures remained open even for zero boundary values.

**We resolve this open problem in this range** by establishing a comparison principle valid for all $1\le k\le n$. The key step is a maximum inequality for $k$-Hessian measures. Moreover, on bounded $k$-hyperconvex domains, we establish existence, uniqueness and stability for arbitrary finite nonnegative measures under a weak zero boundary condition.

**All the main results have been formally verified in Lean 4.**

## Repository contents

This repository contains our paper, a companion note on alternative proofs and the Lean 4 formalization of the main results.

| Folder | Documents and code |
|---|---|
| [Manuscript](manuscript/) | [Paper (PDF)](manuscript/hessian-uniqueness.pdf) · [LaTeX source](manuscript/hessian-uniqueness.tex) |
| [Alternative proofs](alternative-proofs-and-lean/) | [Appendices B and C (PDF)](alternative-proofs-and-lean/alternative-proofs.pdf) · [LaTeX source](alternative-proofs-and-lean/alternative-proofs.tex) |
| [Lean formalization](lean/) | [Proof guide](lean/README.md) · [Verification summary](lean/Verification.txt) |

In the companion note, Appendix B gives a direct proof of Lemma 4.3. Appendix C presents alternative arguments for Theorem 1.4 and explains why constant densities suffice for the local Dirichlet problems in Lean.

The verification covers Theorems 1.1, 1.2 and 1.4 for all $1 \leq k \leq n$. All five verification audits have passed. The proofs of these results depend only on the standard Lean axioms.

For a summary of the verification, see [Verification.txt](lean/Verification.txt). For the precise mathematical statements and their hypotheses as printed by Lean, see [Statements.txt](lean/Statements.txt).

The [verification plan](lean/PLAN.md) matches each result with its Lean declaration and explains where the proofs differ. The [proof guide](lean/README.md) describes the modules and their dependencies.

## Main results

The table follows the current manuscript. Each statement links to its original declaration. The aliases in the last column belong to the namespace `Hessian.Verified.Paper`.

| Manuscript | Verification status | Lean statement | Current alias |
|---|---|---|---|
| Theorem 1.1, p. 2 | **Verified** | [Comparison](lean/Hessian/MaximumAll.lean#L42) and [uniqueness for prescribed boundary values](lean/Hessian/MaximumAll.lean#L50) | [theorem_1_1](lean/Hessian/MaximumAll.lean#L76) and [unique_trace](lean/Hessian/MaximumAll.lean#L77) |
| Theorem 1.2, p. 2 | **Verified** | [Maximum inequality (1.3)](lean/Hessian/MaximumAll.lean#L29) | [theorem_1_2](lean/Hessian/MaximumAll.lean#L78) |
| Definition 1.3, p. 3 | **Defined** | [Weak zero boundary data (1.4)](lean/Hessian/Model.lean#L151) | `Hessian.BoundaryClass` |
| Theorem 1.4(i), p. 3 | **Verified** | [Stability under (1.5)](lean/Stability.lean#L92) | [stability_1_4](lean/Stability.lean#L129) |
| Theorem 1.4(ii), p. 3 | **Verified** | [Existence and uniqueness](lean/ExistDirect.lean#L32) | [theorem_1_4_ii](lean/ExistDirect.lean#L38) |
| Theorem 1.4, p. 3 | **Verified** | [Both parts together](lean/ExistenceResults.lean#L52) | [theorem_1_4](lean/ExistenceResults.lean#L68) |

The original names remain available. In particular, `Hessian.Verified.theorem_1_1` proves the maximum inequality in Theorem 1.2, while `Hessian.Verified.corollary_1_2` proves comparison in Theorem 1.1.

## Proof guides

- Section 2 covers [local estimates](lean/ESTIMATES.md) and [approximation](lean/APPROXIMATION.md).
- Section 3 proves [Lemma 3.1](lean/Hessian/RegLemma.lean#L29) by [descending induction on the Newton tensors](lean/LEMMA-3-1.md).
- [Section 4](lean/SECTION-4.md) proves Theorem 1.2 first and then deduces Theorem 1.1. Lean uses the [alternative proof of Lemma 4.3 in Appendix B](lean/LIOUVILLE-STRATEGY.md).
- Subsection 5.1 uses [Proposition 5.3](lean/SectionFive.lean#L56) and treats [stability](lean/STABILITY.md) and [existence and uniqueness](lean/EXISTENCE.md). The [direct construction](lean/NONLINEAR.md) explains the changes to the argument in Appendix C.
- Subsection 5.2 characterizes solutions by [truncations in Proposition 5.4](lean/SectionFiveTruncations.lean#L106) and the boundary class by [capacity in Corollary 5.5](lean/SectionFiveCriterion.lean#L117).

Lean build products are kept separately.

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

After building the project, run [`./review`](lean/review) from `lean/` to print the selected statements and their axiom dependencies. To compare them with the saved output, run `./review | diff -u Statements.txt -`.

The [reference update](lean/reference-update.log) records the checks of the six manuscript aliases and the revised modules, including the trace and positivity check for (3.14). The [Subsection 5.2 record](lean/section-five-current.log) includes SHA-256 hashes of all 387 Lean sources. To compare the files to that record on macOS, run the following from `lean/`.

```bash
grep -E '^[[:xdigit:]]{64}  .*\.lean$' section-five-current.log | shasum -a 256 -c -
```

Other logs document earlier versions. The audits check axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. Each formal result retains the hypotheses in its Lean statement. The correspondence with the written mathematics requires separate review.
