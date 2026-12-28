# Hessian measures II and the uniqueness project

The transferred project formalizes part of Neil S. Trudinger and Xu-Jia Wang, *Hessian measures II*, reference [35] in the manuscript. The transferred files follow the numbering of [35]. For instance, its Lemma 2.2 concerns distributions. Lemma 2.2 in the manuscript concerns integration by parts.

The [combined verification plan](PLAN.md) tracks these results against the current manuscript. The [local theory guide](ESTIMATES.md) lists the exact higher-order estimates and convergence theorems proved since the transfer.

## What changed in the uniqueness proof

For $1\le k\le n$ on an open set $\Omega$, [PaperPhi.graph](Hessian/EstPaper.lean#L15) constructs the Hessian measure for every admissible field. For admissible $u_i,u$, [PaperPhi.weak](Hessian/EstPaper.lean#L18) proves
\[
u_i\longrightarrow u \quad\text{in }L^1_{\mathrm{loc}}(\Omega)
\quad\Longrightarrow\quad
\mu_k[u_i]\rightharpoonup\mu_k[u]\quad\text{locally in }\Omega .
\]
[PaperPhi.weak](Hessian/EstPaper.lean#L18) tests against every real continuous compactly supported function. [Hessian.TW2.measure_theory](Hessian/EstMeasure.lean#L28) gives the compact-set upper bound and open-set lower bound. On each compact subset of $\Omega$, a smooth approximating sequence must eventually be $C^2$ and have Hessians in the closed cone. The sequence $u_i$ in the continuity statement may be nonsmooth.

The proof adapts the diagonal argument in Section 5 of [35]. Given \(K\subset U\), with \(K\) compact and \(U\) open, choose a compact \(L\) such that \(K\subset\operatorname{int} L\subset L\subset U\). If \(\mu_k[u_i]\big(K\big)\) exceeds a fixed threshold, sufficiently good smooth approximations have mass above that threshold on \(\operatorname{int} L\). Choose [one approximant for each \(i\)](Hessian/TW2Diagonal.lean) so that these inequalities hold and the selected functions approximate \(u\). The upper bound on \(L\) for this sequence yields the compact upper bound by outer regularity. Reversing the roles of the open and compact bounds yields the open lower bound by inner regularity.

For the exact [starter goals](Hessian/TW2Goals.lean), [Hessian.TW2.goal_iff](Hessian/TW2Application.lean) proves that the local measure theorem on an open set is equivalent to the conjunction of two statements.

1. **[Approximation](Hessian/ApproxCone.lean) is proved for \(1\le k\le n\).** Every viscosity \(k\)-convex field is finite almost everywhere, locally integrable and admits a locally smooth admissible approximating sequence.
2. **[SmoothLimit](Hessian/EstMeasure.lean) is proved for $1\le k\le n$.** Every such approximating sequence has a local weak Radon limit. The limit may initially depend on the sequence.

The [interleaving argument](Hessian/TW2Interleave.lean) identifies the limits of any two approximations. The diagonal argument then proves continuity. [Hessian.TW2.target](Hessian/EstLocal.lean#L11) therefore establishes the original target. Uniqueness of a solution for a prescribed measure is a further question.

The [local decreasing approximation](Hessian/ApproxAdmissible.lean) used in Lemma 2.1 of the manuscript is also proved, including pointwise convergence at poles. The [proof](APPROXIMATION.md) starts with the viscosity definition and uses heat comparison and localized kernels. The original [Lemma 2.4 formalization](Hessian/TW2Approximation.lean) uses submean inequalities for truncations. The proof here establishes the forward approximation assertion needed by the project in its own definitions. The equivalence with that separate formulation remains to be proved.

## How the definitions fit together

| Question | Result |
|---|---|
| Do the smooth operators agree? | [TW2Bridge](Hessian/TW2Bridge.lean) proves preservation of volume, equality of the principal-minor formulas and the Hessians under the coordinate change, and equivalence of smooth admissibility on open sets. The norm and balls need not be identical. |
| Does almost everywhere order imply pointwise order? | [Approx.representatives](Hessian/ApproxOrder.lean#L44) proves this directly for the viscosity class. [TW2.KConvex.le_of_ae](Hessian/TW2Order.lean#L32) is the corresponding order result for the submean class. |
| Is this used in a uniqueness proof? | [Verified.unique_all](Hessian/MaximumAll.lean#L60) uses the constructed Hessian measure, mass order and the maximum inequality. [Domain.canonical_chart](Hessian/SectionFour.lean) supplies the coordinate charts. |
| Which limit is checked in the archive's notation? | [TW2.patch_smooth_limit](Hessian/EstPatch.lean#L99) proves the regular weak limit against continuous compactly supported tests whenever an approaching sequence of patches is given. The archive's original [main reduction](Hessian/TW2Assembly.lean) still lists its own hypotheses. |

[Hessian.euclidean_tests](Hessian/EstMeasure.lean#L12) is used in both formulations of the smooth limit. The proof uses a direct [comparison of smooth approximations](Hessian/EstCompare.lean). The result for the manuscript avoids any assumption identifying the viscosity class with the archive's submean class.

## Scope and remaining work

The combined project proves the local mass estimate [35, Theorem 3.1], the weighted gradient estimate for $2\le k\le n$ with the strict exponent condition of Theorem 4.1, the integer cases $j+q=k$ of Theorem 4.3 used here, and the smooth limit in the two models. [TW2.local_estimates](Hessian/EstUniformBall.lean#L76) supplies both scaled estimates in the manuscript. The proof does not require the imported `ReplacementStep` or `ComparisonArgument`.

[TW10.ordered_data](Hessian/TW10General.lean#L110) and [TW10.uniqueness](Hessian/TW10General.lean#L126) establish classical comparison and uniqueness for variable data on bounded open sets. [UnitQuadratic](Hessian/UnitQuadratic.lean) proves classical solvability on balls for quadratic boundary data and nonnegative constant right-hand side. [UnitPerron](Hessian/UnitPerron.lean) constructs a Lipschitz viscosity solution on the unit ball for right-hand side one and smooth boundary values. The full smooth existence assertion of [35, Theorem 3.2] remains unproved here. The [direct proof of Lemma 4.3](LIOUVILLE-STRATEGY.md) removes that dependency from the maximum theorem.

In the archive's model, [DenseSmooth](Hessian/TW2Density.lean) and [MeasureToL1](Hessian/TW2Extension.lean) are separate questions. [Verified.moving_integrals](Hessian/EstContinuous.lean#L58) proves the diagonal case of [36, Theorem 2.6] required for locality. See the [verification plan](PLAN.md) for existence, stability and the remaining statements of Section 5.
