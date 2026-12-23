# Lean verification plan for the real k-Hessian equation

This plan follows the current manuscript. It includes the [formalization of Hessian measures II, now reference 12](TRANSFER.md). Numbers below refer to our paper unless a reference is specified.

**Lemma 3.1 is proved in Lean for every $1\le k\le n$.** The [theorem](Hessian/RegLemma.lean) includes the support condition (3.3). The [proof guide](LEMMA-3-1.md) describes the construction and changes of proof.

**Section 4.** For $1\le k\le n$, the maximum inequality, comparison and uniqueness in $\mathcal F_k(\Omega)$ are proved under the stated hypotheses. For Lemma 4.3 the formal proof uses the [direct argument](LIOUVILLE-STRATEGY.md) in Appendix B. The [Section 4 guide](SECTION-4.md) compares the two proofs in the manuscript. The main paper keeps the short proof using [12, Theorem 3.2].

**How to read the status.** *Proved* means the indicated result is checked with its mathematical hypotheses and no outstanding PDE input. Some proofs in Lean use alternative arguments. Earlier conditional results establish implications with additional analytic hypotheses.

**The local Hessian measure theorem is proved for $1\le k\le n$.** [Hessian.TW2.target](Hessian/EstLocal.lean) proves the original [target](Hessian/TW2Goals.lean) on any open set. [PaperPhi](Hessian/EstPhi.lean) proves that the manuscript’s definition agrees with the formulation using quadratic tests. The [approximation](APPROXIMATION.md) and [convergence proofs](ESTIMATES.md) supply the local hypotheses of the maximum and comparison arguments.

## Main results

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Theorem 1.1, maximum inequality | **Proved** | [Verified.theorem_1_1 and Verified.maximum_endpoints](Hessian/MaximumAll.lean) use the constructed measure and the manuscript definition of $\Phi^k$. |
| Corollary 1.2, comparison | **Proved** | [Verified.corollary_1_2 and Verified.unique_trace](Hessian/MaximumAll.lean) cover the collar condition and common finite boundary values. |
| Theorem 1.3, uniqueness in $\mathcal F_k(\Omega)$ | **Proved** | [Verified.unique_all](Hessian/MaximumAll.lean) uses direct comparison. [Verified.unique_via_capacity](SectionFive.lean) follows Proposition 5.2 as in the paper. |
| Theorem 1.3(i), stability | **Proved** | [Verified.stability_1_3](Stability.lean) constructs the unique solution for the limiting measure and proves $L^1(\Omega)$ convergence for $1\le k\le n$. See the [proof guide](STABILITY.md) and [audit](stability.log). |
| Theorem 1.3(ii), $1\le k\le n$ | **Proved** | [Verified.theorem_1_3_ii](ExistDirect.lean) proves existence and uniqueness for arbitrary finite nonnegative measures. [Verified.theorem_1_3](ExistenceResults.lean) combines both parts. The [direct proof](NONLINEAR.md) constructs weak solutions on balls with constant density. |

## Section 2 and Appendix A

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Admissible approximation in Section 2.1 | **Proved** | [TW2.approximation](Hessian/ApproxCone.lean) gives almost everywhere finiteness, local integrability and one locally $L^1$ convergent admissible sequence. [TW2.admissible_approximation](Hessian/ApproxAdmissible.lean) gives a smooth decreasing sequence on each relatively compact open subset, including convergence at poles. The proof constructs its own kernels. Monotonicity of every standard radial mollification is a separate statement. |
| Pointwise recovery | **Proved** | [Approx.representatives](Hessian/ApproxOrder.lean) proves that almost everywhere order implies pointwise order for the viscosity representatives on the original open domain. |
| (2.1), addition | **Proved** | [PaperPhi.addition](Hessian/EstPaper.lean) proves admissibility of $u+v$ and $\mu_k[u]+\mu_k[v]\le\mu_k[u+v]$ for arbitrary admissible $u,v$. |
| Lemma 2.1, locality and (2.2) | **Proved** | [PaperPhi.branch and PaperPhi.off_poles](Hessian/EstPaper.lean) cover the strict branch and finite ties. The [weighted limit](Hessian/EstOrder.lean) proves the diagonal case of [13, Theorem 2.6] on every interior patch. |
| Lemma 2.2, (2.3)–(2.4) | **Proved** | [PaperPhi.balance and PaperPhi.weighted](Hessian/EstPaper.lean) prove the mass identity and weighted inequality from admissibility. Continuous admissible tests may have either sign. |
| Theorem 2.3, (2.5)–(2.6) | **Proved** | [TW2.local_estimates](Hessian/EstUniformBall.lean) gives both scaled estimates with one constant for all indicated orders. [ClassicalBounds.estimates](Hessian/EstClassical.lean) supplies the formulation used in Section 3, including monotonicity of the averages. |
| Proposition 2.4, Newton tensors (i)–(iv) | **Proved** | [NewtonSection](Hessian/NewtonSection.lean) proves normalization, trace, polarization, positivity on the closed cone and vanishing divergence, including the local form. |
| Lemma 2.5 and Appendix A | **Proved** | [Sigma.positive, Sigma.trace, Sigma.first and Sigma.cubic](Hessian/Sigma.lean) prove positivity, (2.7), the first-order case and (2.8). The [matrix proof](Hessian/Matrix.lean) includes the reduction to adapted coordinates and passage to the closed cone. |

## Section 3

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 3.1, proportionality | **Proved** | [Verified.lemma_3_1](Hessian/RegLemma.lean) uses the viscosity class and the Hessian measure constructed from the smooth approximation graph. The conclusion is pointwise, including at poles. |
| Approximation before (3.5) | **Proved** | [Reg.whole_approximation](Hessian/RegRadial.lean) provides one radial kernel, with pointwise convergence on the whole space. [Conditional.at_pole](Hessian/RegPole.lean) also recovers the pole limit for any decreasing, strictly negative smooth admissible sequence converging almost everywhere to the real representative. |
| Lemma 3.2, growth estimate (3.4) | **Proved** | [Growth.matrix_growth_open](Hessian/OpenGrowth.lean) works on the open ball. It includes the limiting argument at the outer radius and permits infinite outer integrals. |
| (3.12)–(3.13), the matrix field | **Proved** | [fieldtrace_3_13](Audit.lean) combines [positive semidefiniteness](Hessian/Matrix.lean) and [Error.scaled_trace](Hessian/Error.lean) for the scaled matrix. The Lean index is $i=j-1$. |
| Lemma 3.3, (3.14) to (3.15) | Proved in the descent | [Step.Data.products](Hessian/Step.lean), [Divergence.divergence_compact](Hessian/Divergence.lean), [Error.spectral_compact](Hessian/Error.lean) and [the splitting argument](Hessian/Descent.lean) control the two normalized errors via the split in (3.16) and the bounds in (3.17). [Pair.bounds](Hessian/ClassicalBounds.lean) supplies the uniform estimates used with the localized decay in (3.14). |
| Lemma 3.4, (3.14) to (3.18) | Proved in the descent | [Step.Data.lower_decay](Hessian/Step.lean) uses the growth bound (3.19) and localized decay (3.14) to prove the descent on balls. [ClassicalBounds.Pair.bounds](Hessian/ClassicalBounds.lean) supplies these bounds from the estimates and regularity above. The Lean index is $i=j-1$. A compact set is controlled by an enclosing ball. |

Condition (3.3) uses the **union** of the pole sets. The common pole set in Theorem 1.1 is their **intersection**. At the end of the descent [Verified.zero_energy](Hessian/EstIdentities.lean) proves $\rho_{0,m}=|W_m|\,|D\vartheta_m|^2$ for an arbitrary symmetric matrix in the Newton tensor. [Reg.rigidity](Hessian/RegZoom.lean) applies the proved Lemma 3.1 to the representatives in the rescaling argument.

## Section 4

The names of the Lean declarations retain the earlier numbering of Lemmas 4.2 and 4.3.

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 4.1, choice of scales | **Proved** | [Verified.lemma_4_1](Hessian/SectionFour.lean) uses [Zoom.Profile](Hessian/Zoom.lean) for the strictly decreasing radii, the common normalizing factors, the centered limits and the growth bound. [Reg.zoom_theory](Hessian/WindowTheory.lean) proves local compactness and identifies the Hessian limits on expanding balls. |
| Lemma 4.2, common tangent | **Proved** | [Verified.lemma_4_3_limits](Hessian/SectionFour.lean) proves the measure limits and transfer property. [Verified.lemma_4_3](Hessian/SectionFour.lean) uses Lemma 4.3 and the normalization in (4.3) to exclude $\beta=0$. |
| Lemma 4.3, Liouville theorem | **Proved** | [Verified.lemma_4_2](Hessian/PaperLiouville.lean) proves pointwise constancy for $2\le k\le n$ under the $o(R)$ mean growth condition via [Reg.Perron.direct](Hessian/LipDirect.lean). |
| (4.10), density at common poles | **Proved** | [Verified.sharp_middle](Hessian/SectionFour.lean) proves the assertion with at most one exceptional multiplier at almost every common pole. |

## Section 5

### 5.1 Proof of Theorem 1.3

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 5.1, order of total masses | **Proved** | [Verified.lemma_5_1](SectionFive.lean) proves both membership in $\mathcal F_k(\Omega)$ and (5.2) using [Boundary.order](Hessian/Boundary.lean) and [Verified.local_laws](Hessian/EstLocal.lean). |
| (5.3), recovery of total mass | **Proved** | [Verified.mass_recovery_5_3](SectionFiveBounds.lean) treats $u_m=\max\{u,m\zeta\}$ with the exhaustion in (5.1). Lean uses $m=j+1$. |
| Proposition 5.2, capacity comparison | **Proved** | [Verified.proposition_5_2 and Verified.comparison_5_2](SectionFive.lean) prove (5.5) for the capacity in (5.4) and its pointwise consequence for $1\le k\le n$. The first function may have infinite total mass. |
| (5.6), diameter bound | **Proved** | [Verified.estimate_5_4](ExistDiameter.lean) treats both $k=1$ and $k>1$. |
| Lemma C.2, smooth data | **Proved** | [Verified.smooth_dirichlet](ExistDirect.lean) uses a [local mass bound](ExistGain.lean) and the [covering argument](ExistBallBound.lean). The earlier proof using polynomial data in Appendix C is discussed [separately](EXISTENCE.md). |

### 5.2 Characterizations in terms of truncations and capacity

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| (5.8), capacity bound | **Proved** | [Verified.capacity_bounds and Verified.pole_capacity_zero](SectionFiveBounds.lean) give both bounds on scaled capacity and the zero capacity of the pole set. |
| (5.9), diffuse and singular parts | **Proved** | [Verified.parts_exists and Verified.parts_unique](SectionFiveParts.lean) prove existence and uniqueness for a finite datum using Borel sets of zero capacity. |
| Proposition 5.3, truncations | **Proved** | [Verified.proposition_5_3](SectionFiveTruncations.lean) includes the decomposition, the equivalence and both identities (5.11). [Hessian.truncated_iff_tests](SectionFiveNarrow.lean) identifies the convergence in (5.10) with bounded continuous tests for real levels tending to infinity. [Equivalence](Hessian/Equivalence.lean) and [Levels](Hessian/Levels.lean) treat the singular part and level masses. |
| Corollary 5.4, capacity criterion | **Proved** | [Verified.corollary_5_4](SectionFiveCriterion.lean) proves (5.13) and (5.14). [Verified.negative_or_zero](SectionFiveSign.lean) covers the zero case. The converse uses the negative solution with datum $\mathrm dx$ from Theorem 1.3(ii). |

The earlier [Verified.truncations and Verified.unique_truncated](Hessian/Verified.lean) assumed a decomposition. [Verified.capacity_limit and Verified.capacity_converse](Hessian/Verified.lean) required strict negativity, with a finite-mass exhaustion for the converse. These conditional statements remain available separately. The earlier Corollary 5.5 is now Corollary 5.4. The former Remark 5.4 on constructing representatives from measurable functions is absent from the current paper.

## What the local theory settles

[Verified.local_background](Hessian/EstLocal.lean) supplies all three fields of [Verified.Background](Hessian/Verified.lean) for the constructed operator. These are existence of the graph, locality and addition. [Verified.continuous_tests](Hessian/EstContinuous.lean) proves weak convergence against signed continuous compactly supported functions. [Verified.moving_integrals](Hessian/EstContinuous.lean) covers the varying weights used in Lemma 2.1.

[Hessian.TW2.smooth_limit](Hessian/EstMeasure.lean) proves existence of the Radon limit. [Interleaving](Hessian/TW2Interleave.lean) identifies the limits of different approximations. [Diagonal selection](Hessian/TW2Diagonal.lean) proves continuity for nonsmooth admissible sequences with an admissible limit.

The [coordinate change](Hessian/TW2Bridge.lean) preserves volume and identifies the smooth operators. The separate [submean argument](Hessian/TW2Transport.lean) still assumes the implication from the viscosity definition to the submean inequalities. The direct proof of representative order in the main argument avoids this assumption.

## Outside the current proof

**Separate project on [12, Theorem 3.2].** [Classical comparison and uniqueness](Hessian/TW10General.lean) are proved. The [unit-ball construction](Hessian/UnitPerron.lean) supplies a Lipschitz viscosity solution for right-hand side one. Interior smoothness for general smooth boundary data and the full classical existence theorem remain open in this formalization. The proofs of Theorem 1.1, Corollary 1.2 and Theorem 1.3 are independent of these classical solvability questions.

## Verification record

The earlier [core log](verification.log) records a fresh offline build with Lean 4.36.0, an audit of 3,399 theorem declarations including auxiliaries, and kernel replay of all 311 core proof modules. The [Section 5 log](section-5.log) records the five additional theorems and kernel replay of the application module against the same clean build. [AuditSectionFive.lean](AuditSectionFive.lean) verifies that the second uniqueness proof uses both (5.5) and the quadratic capacity test. [Audit.lean](Audit.lean) prints the main theorem types, checks selected dependencies and rejects a dependency on smooth Dirichlet existence in the direct proof. [AuditStability](AuditStability.lean) checks both small-set estimates, local compactness and independence from enclosing-ball majorants and classical solvability. The [existence log](existence.log) records the fresh build and kernel replay of the 49 existence modules. [AuditExistence](AuditExistence.lean) checks the dependencies of both parts of Theorem 1.3 and distinguishes the unconditional proof from the earlier reductions to classical solvability. [File checks](notation-check.log) identify the two earlier manuscript editions. Lean checks the encoded statements and proofs. Correspondence with the typeset mathematics requires separate review.

For the [current Section 5 audit](AuditTruncations.lean), run `./check AuditTruncations.lean` in `lean/` with the local build available. It checks the six additional modules and the dependencies of both new statements, and prints the types and axioms of (5.3), Proposition 5.3 and Corollary 5.4. The [current Section 5 log](section-five-current.log) records a fresh build and kernel replay of these modules and an audit of 33 theorem declarations including auxiliaries. Run `./verify` for a full rebuild and kernel replay.

[Local measure theory](ESTIMATES.md) · [Detailed proof guide](README.md) · [Hessian measures II, reference 12](TRANSFER.md)
