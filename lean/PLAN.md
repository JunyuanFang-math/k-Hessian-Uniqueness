# Lean verification plan for the real k-Hessian equation

The numbering follows the main manuscript and [Appendices B and C of the companion](../alternative-proofs-and-lean/alternative-proofs.pdf). The [transfer report](TRANSFER.md) describes the formalization of Trudinger and Wang’s *Hessian measures II* [46].

**Lemma 3.1 is proved in Lean for every $1\le k\le n$.** The [theorem](Hessian/RegLemma.lean) includes the support condition (3.3). The [proof guide](LEMMA-3-1.md) describes the construction and changes of proof.

**Section 4.** For $1\le k\le n$, Theorem 1.2 implies Theorem 1.1 and also enters the proof of Proposition 5.3, which yields uniqueness in $\mathcal F_k(\Omega)$. For Lemma 4.3 the formal proof uses the [direct argument](LIOUVILLE-STRATEGY.md) in Appendix B. The [Section 4 guide](SECTION-4.md) compares the two proofs. The proof of Lemma 4.3 in the paper uses [46, Theorem 3.2].

**How to read the status.** *Proved* means the indicated result is checked with its mathematical hypotheses and no outstanding PDE input. Some proofs in Lean use alternative arguments. Earlier conditional results establish implications with additional analytic hypotheses.

**The local Hessian measure theorem is proved for $1\le k\le n$.** [Hessian.TW2.target](Hessian/EstLocal.lean#L11) proves the original [target](Hessian/TW2Goals.lean) on any open set. [PaperPhi](Hessian/EstPhi.lean) proves that the manuscript’s definition agrees with the formulation using quadratic tests. The [approximation](APPROXIMATION.md) and [convergence proofs](ESTIMATES.md) supply the local hypotheses of the maximum and comparison arguments.

## Main results

The [aliases for Theorems 1.1 and 1.2](Hessian/MaximumAll.lean#L76-L78) in `Hessian.Verified.Paper` follow the current numbering. In earlier logs, `Verified.corollary_1_2` gives comparison, `Verified.theorem_1_1` gives the maximum inequality and `Verified.theorem_1_3` combines both parts of Theorem 1.4. These names remain valid.

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Theorem 1.1, comparison and uniqueness | **Proved** | [Verified.Paper.theorem_1_1](Hessian/MaximumAll.lean#L42) and [Verified.Paper.unique_trace](Hessian/MaximumAll.lean#L50) cover the collar condition and the pointwise boundary limits in (1.2). |
| Theorem 1.2, maximum inequality | **Proved** | [Verified.Paper.theorem_1_2](Hessian/MaximumAll.lean#L29) and [Verified.maximum_endpoints](Hessian/MaximumAll.lean#L35) use the constructed measure and the manuscript definition of $\Phi^k$. |
| Definition 1.3, weak zero boundary data | Defined | [Hessian.BoundaryClass](Hessian/Model.lean#L151) includes bounded approximants with zero boundary limits, local $L^1$ convergence and the uniform mass bound of (1.4). |
| Theorem 1.4, uniqueness in $\mathcal F_k(\Omega)$ | **Proved** | [Verified.unique_all](Hessian/MaximumAll.lean#L60) uses direct comparison. [Verified.unique_via_capacity](SectionFive.lean#L123) follows Proposition 5.3 as in the paper. |
| Theorem 1.4(i), stability | **Proved** | [Verified.Paper.stability_1_4](Stability.lean#L92) constructs the unique solution for the limiting measure and proves $L^1(\Omega)$ convergence for $1\le k\le n$. See the [proof guide](STABILITY.md) and [audit](AuditStability.lean). |
| Theorem 1.4(ii), $1\le k\le n$ | **Proved** | [Verified.Paper.theorem_1_4_ii](ExistDirect.lean#L32) proves existence and uniqueness for arbitrary finite nonnegative measures. [Verified.Paper.theorem_1_4](ExistenceResults.lean#L52) combines both parts. The [direct proof](NONLINEAR.md) constructs weak solutions on balls with constant density. |

## Section 2 and Appendix A

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Admissible approximation in Section 2.1 | **Proved** | [TW2.approximation](Hessian/ApproxCone.lean#L81) gives almost everywhere finiteness, local integrability and one locally $L^1$ convergent admissible sequence. [TW2.admissible_approximation](Hessian/ApproxAdmissible.lean#L19) gives a smooth decreasing sequence on each relatively compact open subset, including convergence at poles. The proof constructs its own kernels. Monotonicity of every standard radial mollification is a separate statement. |
| Pointwise recovery | **Proved** | [Approx.representatives](Hessian/ApproxOrder.lean#L44) proves that almost everywhere order implies pointwise order for the viscosity representatives on the original open domain. |
| (2.1), superadditivity | **Proved** | [PaperPhi.addition](Hessian/EstPaper.lean#L25) proves admissibility of $u+v$ and $\mu_k[u]+\mu_k[v]\le\mu_k[u+v]$ for arbitrary admissible $u,v$. |
| Lemma 2.1, locality and (2.2) | **Proved** | [PaperPhi.branch](Hessian/EstPaper.lean#L30) and [PaperPhi.off_poles](Hessian/EstPaper.lean#L36) cover the strict branch and finite ties. The [weighted limit](Hessian/EstOrder.lean) proves the diagonal case of [47, Theorem 2.6] on every interior patch. |
| Lemma 2.2, (2.3)–(2.4) | **Proved** | [PaperPhi.balance](Hessian/EstPaper.lean#L42) and [PaperPhi.weighted](Hessian/EstPaper.lean#L48) prove the mass identity and weighted inequality from admissibility. Continuous admissible tests may have either sign. |
| Theorem 2.3, (2.5)–(2.6) | **Proved** | [TW2.local_estimates](Hessian/EstUniformBall.lean#L76) gives both scaled estimates with one constant for all indicated orders. [ClassicalBounds.estimates](Hessian/EstClassical.lean#L62) supplies the formulation used in Section 3, including monotonicity of the averages. |
| Proposition 2.4, Newton tensors (i)–(iv) | **Proved** | [NewtonSection](Hessian/NewtonSection.lean) proves normalization, trace, polarization, positivity on the closed cone and vanishing divergence, including the local form. |
| Lemma 2.5 and Appendix A | **Proved** | [Sigma.positive](Hessian/Sigma.lean#L207), [Sigma.trace](Hessian/Sigma.lean#L201), [Sigma.first](Hessian/Sigma.lean#L218) and [Sigma.cubic](Hessian/Sigma.lean#L253) prove positivity, (2.7), the first-order case and (2.8). The [matrix proof](Hessian/Matrix.lean) includes the reduction to adapted coordinates and passage to the closed cone. |

## Section 3

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 3.1, proportionality | **Proved** | [Verified.lemma_3_1](Hessian/RegLemma.lean#L29) uses the viscosity class and the Hessian measure constructed from the smooth approximation graph. The conclusion is pointwise, including at poles. |
| Approximation before (3.5) | **Proved** | [Reg.whole_approximation](Hessian/RegRadial.lean#L73) provides one radial kernel, with pointwise convergence on the whole space. [Conditional.at_pole](Hessian/RegPole.lean) also recovers the pole limit for any decreasing, strictly negative smooth admissible sequence converging almost everywhere to the real representative. |
| Lemma 3.2, growth estimate (3.4) | **Proved** | [Growth.matrix_growth_open](Hessian/OpenGrowth.lean#L58) works on the open ball. It includes the limiting argument at the outer radius and permits infinite outer integrals. |
| (3.12)–(3.14), the matrix field and error | **Proved** | For the [matrix in (3.12)](Hessian/Error.lean#L77) and the [normalized error from (3.13)](Hessian/Error.lean#L88), [fieldtrace_3_13](Audit.lean#L567) verifies (3.14) by combining [positive semidefiniteness](Hessian/Matrix.lean) and [Error.scaled_trace](Hessian/Error.lean#L104) for the scaled matrix. The Lean index is $i=j-1$. |
| Lemma 3.3, (3.15) to (3.16) | Proved in the descent | [Step.Data.products](Hessian/Step.lean#L117), [Divergence.divergence_compact](Hessian/Divergence.lean#L162), [Error.spectral_compact](Hessian/Error.lean#L359) and [the splitting argument](Hessian/Descent.lean) control the two normalized errors via the split in (3.17) and the bounds in (3.18). [Pair.bounds](Hessian/ClassicalBounds.lean#L580) supplies the uniform estimates used with the localized decay in (3.15). |
| Lemma 3.4, (3.15) to (3.19) | Proved in the descent | [Step.Data.lower_decay](Hessian/Step.lean#L152) uses the growth bound (3.20) and localized decay (3.15) to prove the descent on balls. [ClassicalBounds.Pair.bounds](Hessian/ClassicalBounds.lean#L580) supplies these bounds from the estimates and regularity above. The Lean index is $i=j-1$. A compact set is controlled by an enclosing ball. |

Condition (3.3) uses the **union** of the pole sets. The common pole set in Theorem 1.2 is their **intersection**. At the end of the descent [Verified.zero_energy](Hessian/EstIdentities.lean#L29) proves $\rho_{0,m}=|W_m|\,|D\vartheta_m|^2$ for an arbitrary symmetric matrix in the Newton tensor. [Reg.rigidity](Hessian/RegZoom.lean#L36) applies the proved Lemma 3.1 to the representatives in the rescaling argument.

## Section 4

Section 4 proves the maximum inequality (Theorem 1.2) before comparison (Theorem 1.1). The bound on the common pole set in (1.6) reappears as (4.1). The [recovery argument](Hessian/Multipliers.lean#L131) uses the density estimate (4.10) and the compact upper bound. The Lean declarations for Lemmas 4.2 and 4.3 retain their earlier numbers.

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 4.1, choice of scales | **Proved** | [Verified.lemma_4_1](Hessian/SectionFour.lean#L54) uses [Zoom.Profile](Hessian/Zoom.lean) for the strictly decreasing radii, the common normalizing factors, the centered limits and the growth bound. [Reg.zoom_theory](Hessian/WindowTheory.lean#L18) proves local compactness and identifies the Hessian limits on expanding balls. |
| Lemma 4.2, common tangent | **Proved** | [Verified.lemma_4_3_limits](Hessian/SectionFour.lean#L79) proves the measure limits and transfer property. [Verified.lemma_4_3](Hessian/SectionFour.lean#L110) uses Lemma 4.3 and the normalization in (4.3) to exclude $\beta=0$. |
| Lemma 4.3, Liouville theorem | **Proved** | [Verified.lemma_4_2](Hessian/PaperLiouville.lean#L60) proves pointwise constancy for $2\le k\le n$ under the $o(R)$ mean growth condition via [Reg.Perron.direct](Hessian/LipDirect.lean#L57). |
| (4.10), density at common poles | **Proved** | [Verified.sharp_middle](Hessian/SectionFour.lean#L136) proves the assertion with at most one exceptional multiplier at almost every common pole. |

## Section 5

After the insertion of Remark 5.2, the Lean declaration names and the audit logs retain the earlier numbering of Propositions 5.3 and 5.4 and Corollary 5.5.

### 5.1 Proof of Theorem 1.4

| Manuscript or companion | Status | What Lean checks and what remains |
|---|---|---|
| Lemma 5.1, order of total masses | **Proved** | [Verified.lemma_5_1](SectionFive.lean#L14) proves both membership in $\mathcal F_k(\Omega)$ and (5.2) using [Boundary.order](Hessian/Boundary.lean#L39) and [Verified.local_laws](Hessian/EstLocal.lean#L22). |
| Remark 5.2, (5.3) | Proof ingredients | For $u_m=\max\{u,m\zeta\}$, [boundary_of_barriers](Hessian/Existence.lean) proves membership from the uniform mass bound. The converse follows from [Lemma 5.1](SectionFive.lean) and [finiteness of the total mass](Hessian/Dirichlet.lean). Lean uses $m=j+1$. |
| Remark 5.2, (5.4) | Limit proved | [Verified.mass_recovery_5_3](SectionFiveBounds.lean#L21) proves convergence of the total masses. The equality with the supremum follows from this limit and the upper bound in (5.2). |
| Proposition 5.3, capacity comparison | **Proved** | [Verified.proposition_5_2](SectionFive.lean#L56) and [Verified.comparison_5_2](SectionFive.lean#L100) use Theorem 1.2 to prove (5.6) for the capacity in (5.5) and its pointwise consequence for $1\le k\le n$. The first function may have infinite total mass. |
| (5.7), diameter bound | **Proved** | [Verified.estimate_5_4](ExistDiameter.lean#L15) treats both $k=1$ and $k>1$. |
| Approximation of the data, (5.8) and Subsection C.3 | Alternative proof | [Verified.density_approx](ExistDensity.lean#L173) follows Subsection C.3. It uses smooth nonnegative densities supported in the original domain, with mass at most $\mu(\Omega)$ and local weak convergence to $\mu$. |
| Lemma C.2, smooth data | **Proved** | [Verified.smooth_dirichlet](ExistDirect.lean#L27) uses a [local mass bound](ExistGain.lean) and the [covering argument](ExistBallBound.lean). The argument using polynomial data in Subsection C.2 is discussed [separately](EXISTENCE.md). |

### 5.2 Characterizations in terms of truncations and capacity

| Manuscript | Status | What Lean checks and what remains |
|---|---|---|
| (5.9)–(5.10), capacity bounds | **Proved** | [Verified.capacity_bounds](SectionFiveBounds.lean#L41) and [Verified.pole_capacity_zero](SectionFiveBounds.lean#L85) give both bounds on scaled capacity and the zero capacity of the pole set. |
| (5.11), diffuse and singular parts | **Proved** | [Verified.parts_exists](SectionFiveParts.lean#L32) and [Verified.parts_unique](SectionFiveParts.lean#L68) prove existence and uniqueness for a finite datum using Borel sets of zero capacity. |
| Proposition 5.4, truncations | **Proved** | [Verified.proposition_5_3](SectionFiveTruncations.lean#L106) includes the decomposition, the equivalence and both identities (5.13), using the splitting in (5.14). [Hessian.truncated_iff_tests](SectionFiveNarrow.lean#L120) identifies the convergence in (5.12) with bounded continuous tests for real levels tending to infinity. [Equivalence](Hessian/Equivalence.lean) and [Levels](Hessian/Levels.lean) treat the singular part and level masses. |
| Corollary 5.5, capacity criterion | **Proved** | [Verified.corollary_5_4](SectionFiveCriterion.lean#L117) proves (5.15) and (5.16). [Verified.negative_or_zero](SectionFiveSign.lean#L65) covers the zero case. The converse uses the negative solution with datum $\mathrm dx$ from Theorem 1.4(ii). |

The earlier [Verified.truncations](Hessian/Verified.lean#L115) and [Verified.unique_truncated](Hessian/Verified.lean#L122) assumed a decomposition. [Verified.capacity_limit](Hessian/Verified.lean#L129) and [Verified.capacity_converse](Hessian/Verified.lean#L142) required strict negativity, with a finite-mass exhaustion for the converse. These conditional statements remain available separately. The former remark on constructing representatives from measurable functions is absent from the current paper.

## What the local theory settles

[Verified.local_background](Hessian/EstLocal.lean#L18) supplies all three fields of [Verified.Background](Hessian/Verified.lean#L17) for the constructed operator. These are existence of the graph, locality and addition. [Verified.continuous_tests](Hessian/EstContinuous.lean#L16) proves weak convergence against signed continuous compactly supported functions. [Verified.moving_integrals](Hessian/EstContinuous.lean#L58) covers the varying weights used in Lemma 2.1.

[Hessian.TW2.smooth_limit](Hessian/EstMeasure.lean#L22) proves existence of the Radon limit. [Interleaving](Hessian/TW2Interleave.lean) identifies the limits of different approximations. [Diagonal selection](Hessian/TW2Diagonal.lean) proves continuity for nonsmooth admissible sequences with an admissible limit.

The [coordinate change](Hessian/TW2Bridge.lean) preserves volume and identifies the smooth operators. The separate [submean argument](Hessian/TW2Transport.lean) still assumes the implication from the viscosity definition to the submean inequalities. The direct proof of representative order in the main argument avoids this assumption.

## Outside the current proof

**Separate project on [46, Theorem 3.2].** [Classical comparison and uniqueness](Hessian/TW10General.lean) are proved. The [unit-ball construction](Hessian/UnitPerron.lean) supplies a Lipschitz viscosity solution for right-hand side one. Interior smoothness for general smooth boundary data and the full classical existence theorem remain open in this formalization. The proofs of Theorems 1.1, 1.2 and 1.4 are independent of these classical solvability questions.

## Verification record

The [current audit record](reference-update.log) covers the six aliases for Theorems 1.1, 1.2 and 1.4. The [source manifest](section-five-current.log) covers all 387 Lean files.

The earlier [core log](verification.log) records a fresh offline build with Lean 4.36.0, an audit of 3,399 theorem declarations including auxiliaries, and kernel replay of all 311 core proof modules. The [Section 5 log](section-5.log) records the five additional theorems and kernel replay of the application module against the same clean build. [AuditSectionFive.lean](AuditSectionFive.lean) verifies that the second uniqueness proof uses both (5.6) and the quadratic capacity test. [Audit.lean](Audit.lean) prints the main theorem types, checks selected dependencies and rejects a dependency on smooth Dirichlet existence in the direct proof. [AuditStability](AuditStability.lean) checks both small-set estimates, local compactness and independence from enclosing-ball majorants and classical solvability. The [existence log](existence.log) records the fresh build and kernel replay of the 49 existence modules. [AuditExistence](AuditExistence.lean) checks the dependencies of both parts of Theorem 1.4 and distinguishes the unconditional proof from the earlier reductions to classical solvability. [File checks](notation-check.log) identify the two earlier manuscript editions. Lean checks the encoded statements and proofs. Correspondence with the typeset mathematics requires separate review.

For the [current Section 5 audit](AuditTruncations.lean), run `./check AuditTruncations.lean` in `lean/` with the local build available. It checks the six additional modules and the dependencies of both new statements, and prints the types and axioms of the limit in (5.4), Proposition 5.4 and Corollary 5.5. The [current Section 5 log](section-five-current.log) records a fresh build and kernel replay of these modules and an audit of 33 theorem declarations including auxiliaries. Run `./verify` for a full rebuild and kernel replay.

[Local measure theory](ESTIMATES.md) · [Detailed proof guide](README.md) · [Hessian measures II, reference 46](TRANSFER.md)
