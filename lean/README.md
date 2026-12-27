# Lean verification of the real \(k\)-Hessian manuscript

[Verification.txt](Verification.txt) summarizes the checks. [Statements.txt](Statements.txt) displays the hypotheses and conclusions printed by Lean. Run [`./review`](review) after the build to reproduce the statements and their axiom dependencies.

The manuscript places integration by parts in Lemma 2.2, the Newton tensor properties in Proposition 2.4, the support hypothesis of Lemma 3.1 in (3.3) and the growth estimate in Lemma 3.2. The [verification log](verification.log) and [file check](notation-check.log) record earlier editions. In those editions Lemmas 4.2 and 4.3 appeared in reverse order. The Lean declaration names retain that numbering.

See the [verification plan](PLAN.md) for the status of the current manuscript. The [companion PDF](../alternative-proofs-and-lean/alternative-proofs.pdf) contains Appendices B and C on the alternative proofs of Lemma 4.3 and Theorem 1.4. The [proof guide](ESTIMATES.md) lists the checked statements for the measure theorem, the estimates in Section 2 and the weighted convergence argument.

**Current theorem numbers.** After importing `Hessian` and `ExistenceResults`, open `Hessian.Verified`. [Theorem 1.1](Hessian/MaximumAll.lean#L42) gives comparison and [uniqueness](Hessian/MaximumAll.lean#L50). [Theorem 1.2](Hessian/MaximumAll.lean#L29) gives the maximum inequality used in Sections 4 and 5. The [three aliases](Hessian/MaximumAll.lean#L76-L78) follow the order of the paper. [Definition 1.3](Hessian/Model.lean#L151) corresponds to `Hessian.BoundaryClass`. [Paper.stability_1_4](Stability.lean#L92) and [Paper.theorem_1_4_ii](ExistDirect.lean#L32) are the two parts of [Paper.theorem_1_4](ExistenceResults.lean#L52).

The original declarations in the logs remain valid. In the namespace `Hessian.Verified`, `corollary_1_2` gives comparison, `theorem_1_1` gives the maximum inequality and `theorem_1_3` combines both parts of Theorem 1.4.

## Local theory and references [46] and [47]

The [transfer report](TRANSFER.md) compares the uploaded Lean project for Trudinger and Wang's *Hessian measures II* with this manuscript. The current references for *Hessian measures II* and *III* are [46] and [47]. The original source is preserved separately. Imported proofs are in the namespace `TW2`. The manuscript's goals are in `Hessian.TW2`.

For \(1\le k\le n\), [TW2.approximation](Hessian/ApproxCone.lean#L81) proves the unchanged approximation goal from the viscosity definition on an arbitrary open set. [TW2.admissible_approximation](Hessian/ApproxAdmissible.lean#L19) proves smooth decreasing approximation on every relatively compact open subset, including convergence at poles. See the [proof guide](APPROXIMATION.md) for the heat comparison estimate and the distinction between the two sequences.

[Hessian.TW2.target](Hessian/EstLocal.lean#L11) proves the original local measure theorem. [Hessian.TW2.smooth_limit](Hessian/EstMeasure.lean#L22) proves existence of the local weak Radon limit. [Interleaving](Hessian/TW2Interleave.lean) identifies any two limits, and [HasHessian.localWeak](Hessian/TW2Graph.lean#L17) proves continuity. The [weighted convergence theorem](Hessian/EstOrder.lean) covers the diagonal case of [47, Theorem 2.6] used in Lemma 2.1.

[Verified.local_background](Hessian/EstLocal.lean#L18) supplies the graph, locality and addition. [Verified.Paper.theorem_1_2](Hessian/MaximumAll.lean#L29) uses the constructed measure for arbitrary nonnegative common data. The [Section 4 guide](SECTION-4.md) describes the direct proof of Lemma 4.3 and the precise scope of the results on [46, Theorem 3.2].

## Three results from Sections 2 and 3

| Manuscript | Lean statement | Scope |
|---|---|---|
| Lemma 3.2, (3.4) | [Growth.matrix_growth_open](Hessian/OpenGrowth.lean#L58) | Proved on \(B_R\) with \(C^1\) entries and continuous nonnegative error there. The integrals on \(B_R\) may be infinite. |
| Normalization and (i)–(iv) of Proposition 2.4 | [Newton.normalization](Hessian/NewtonSection.lean#L16) and [Newton.property_i through Newton.property_iv_at](Hessian/NewtonSection.lean#L61) | Proved for the principal-minor definition of \(\sigma_j\), including full polarization, positivity on the closed cone and the local divergence identity. |
| Lemma 2.2, (2.3)–(2.4) | [PaperPhi.balance](Hessian/EstPaper.lean#L42) and [PaperPhi.weighted](Hessian/EstPaper.lean#L48) | Proved for admissible functions in the manuscript's formulation. The Hessian measure of each field is constructed. |

Except for the imported results, the names below have the prefix `Hessian.` in Lean. This guide follows the current numbering. The [reference update](reference-update.log) aligns the comments with the revised sections and Appendix A. The original Lean declaration names are unchanged. [Audit.lean](Audit.lean) prints the theorem types and checks their dependencies.

### Lemma 3.2

The matrix field in Lean is written entrywise as \(B_{ij}(x)\). The real numbers \(d,r,R\) correspond to \(\gamma,r,R\) in (3.4), and \(e\) denotes \(\mathcal E\). The two matrix hypotheses express positive semidefiniteness of \(X\) and of \((\operatorname{tr}X/\gamma+\mathcal E)I-X\). The norm of the column divergence is Euclidean.

The proof first applies the estimate at \(r<R_0<R\), then bounds the three nonnegative integrals on \(B_{R_0}\) by the corresponding integrals on \(B_R\). Only the scalar coefficient of the trace term needs a limit as \(R_0\to R^-\). The version `matrix_growth_open_real` uses ordinary real integrals when the three outer densities are integrable. The extended nonnegative integral in `matrix_growth_open` covers the full statement without any boundary regularity.

### Newton tensors

[NewtonSection](Hessian/NewtonSection.lean) uses the same \(T_j\) in the normalization and all four parts of Proposition 2.4. In the notation of Subsection 2.2,
\[
\left.\frac{\mathrm d}{\mathrm dt}\sigma_{j+1}(A+tH)\right|_{t=0}
=T_j(A):H=\operatorname{tr}(T_j(A)H)
\]
for every symmetric matrix \(H\). The argument named `B` in `Newton.normalization` corresponds to \(H\) in the paper.

[TensorTrace](Hessian/TensorTrace.lean) proves \(T_0=I\) and the trace identity in (i) of Proposition 2.4. [NewtonFull](Hessian/NewtonFull.lean) defines the full polarization by the normalized \(j\)-th differential at the origin. It proves symmetry and multilinearity, the diagonal normalization in Subsection 2.2, the derivative formula in (ii) of Proposition 2.4 and the vanishing of the column divergence in (iv) of Proposition 2.4. The local divergence identity only requires \(C^3\) regularity near the point under consideration.

The positivity statement in (iii) of Proposition 2.4 allows \(j\) independently chosen arguments in \(\overline\Gamma_{j+1}\). See [Newton.full_positive](Hessian/PolarCone.lean). The scalar inequality used there is proved as follows.

1. [NewtonPowers](Hessian/NewtonPowers.lean) writes \(\sigma_{j+1}\) as a finite real linear combination of powers of linear forms. [NewtonQuadratic](Hessian/NewtonQuadratic.lean) identifies the polarization with the quadratic form tested on \(q\otimes q\).
2. [SigmaRoots](Hessian/SigmaRoots.lean) proves real-rootedness along the identity from the characteristic polynomial. [SigmaTube](Hessian/SigmaTube.lean), [RootPath](Hessian/RootPath.lean) and [StableSigma](Hessian/StableSigma.lean) extend nonvanishing to complex matrices \(A+iB\) with \(A\) real symmetric and \(B\in\Gamma_{j+1}\).
3. [StableLine](Hessian/StableLine.lean) proves the sign of the imaginary part of the logarithmic derivative. [PolarCone](Hessian/PolarCone.lean) uses it to differentiate in one admissible direction at a time and passes to the closed cone by adding \(\varepsilon I\) to each argument.

The application in Lemma 3.3 only needs \(T_j[H,A,\ldots,A]\). [Newton.provedLaws](Hessian/TensorTrace.lean) supplies this case directly. Its shorter positivity proof uses [superadditivity of the elementary symmetric functions](Hessian/MixedCone.lean), proved through [the elementary symmetric quotients](Hessian/ConeAddition.lean). `Newton.full_S` identifies this tensor with the corresponding full polarization.

### Lemma 2.2

Let \(D\Subset\Omega\) be open, \(K\subset D\) compact and \(a=b\) on \(\Omega\setminus K\). For \(1\le k\le n\), the individual statements prove
\[
\mu_a(D)=\mu_b(D),\qquad
\int_D\psi\,\mathrm d\mu_a\le\int_D\psi\,\mathrm d\mu_b
\quad\text{if }a\le b .
\]
The equality also holds for every measurable \(D\) containing \(K\). The continuous test \(\psi\) in the inequality may have either sign. The compact versions are `graphCompactBalance` and `graphCompactWeighted`.

[HasHessian](Hessian/Model.lean) records admissibility, almost-everywhere finiteness, local integrability, the Radon property, existence of a local smooth admissible approximation and weak convergence for every such approximation. [PaperPhi.graph](Hessian/EstPaper.lean#L15) supplies this graph for each admissible function. The proof of (2.4) uses the graph for the test function as well.

[paperPhi_iff](Hessian/EstPhi.lean) identifies the quadratic tests and local properness used by Lean with the manuscript's $C^2$ tests and componentwise properness. [PaperPhi.weak](Hessian/EstPaper.lean#L18) gives convergence against continuous compactly supported tests. For stability under the uniform mass bound and local weak convergence in (1.5), see [Theorem 1.4(i)](Stability.lean#L92).

[Interpolation along the segment](Hessian/SmoothIBPPath.lean) and [two integrations by parts](Hessian/SmoothIBP.lean) prove the smooth formulas. [Mollification](Hessian/Mollification.lean) constructs a common smoothing by an exhaustion and normalized convolution. [ConvolvedCone](Hessian/ConvolvedCone.lean) proves admissibility of that smoothing by testing the local \(L^1\) limit against derivatives of the kernel. [IntegrationLimit](Hessian/IntegrationLimit.lean) and [IntegrationPatch](Hessian/IntegrationPatch.lean) pass to the limit by compact and open set inequalities. This avoids assuming that either limiting measure vanishes on \(\partial D\).

## Effect on the manuscript

The maximum inequality, comparison and uniqueness are **proved for $1\le k\le n$**. The proof of Lemma 4.3 in the paper uses [46, Theorem 3.2]. The formalization follows the [direct Liouville argument](LIOUVILLE-STRATEGY.md) in Appendix B.

| Result | Lean declaration | Main point to inspect |
|---|---|---|
| Lemma 3.1 | [Verified.lemma_3_1](Hessian/RegLemma.lean#L29) | Proved for \(1\le k\le n\) with (3.3). The [proof guide](LEMMA-3-1.md) explains the pointwise conclusion, the three ranges and the application in Section 4. |
| Lemmas 4.1–4.3 | [SectionFour](Hessian/SectionFour.lean), [PaperLiouville](Hessian/PaperLiouville.lean) | The proofs cover the scales, both centered limits, the nonzero tangent in Lemma 4.2 (`Verified.lemma_4_3`) and pointwise constancy in Lemma 4.3 (`Verified.lemma_4_2`). |
| (4.10) and Theorem 1.2 | [Verified.sharp_middle](Hessian/SectionFour.lean#L136), [Verified.Paper.theorem_1_2](Hessian/MaximumAll.lean#L29) | At most one exceptional multiplier is allowed at each common pole outside a null set. All three ranges of $k$ are proved. |
| Theorem 1.1 | [Verified.Paper.theorem_1_1](Hessian/MaximumAll.lean#L42) and [Verified.Paper.unique_trace](Hessian/MaximumAll.lean#L50) | Comparison uses the collar inequality. Equality of the finite boundary limits suffices for uniqueness. |
| Lemma 5.1 and Proposition 5.3 | [Verified.lemma_5_1](SectionFive.lean#L14), [Verified.proposition_5_2](SectionFive.lean#L56) and [Verified.comparison_5_2](SectionFive.lean#L100) | The order of total masses (5.2), the capacity estimate (5.6) and comparison are proved for $1\le k\le n$. |
| Theorem 1.4(i) | [Verified.Paper.stability_1_4](Stability.lean#L92) | [Stability](STABILITY.md) constructs the unique solution for the limiting measure and proves global $L^1$ convergence for all orders. |
| Theorem 1.4(ii) | [Verified.Paper.theorem_1_4_ii](ExistDirect.lean#L32) | [Existence and uniqueness](NONLINEAR.md) for every finite nonnegative measure and $1\le k\le n$. [Verified.Paper.theorem_1_4](ExistenceResults.lean#L52) includes stability for the same solution. |
| Remark 5.2, limit in (5.4), and (5.9)–(5.10) | [Verified.mass_recovery_5_3](SectionFiveBounds.lean#L21) and [Verified.capacity_bounds](SectionFiveBounds.lean#L41) | Total mass converges for the barrier approximation. The capacity bounds imply that the pole set has zero capacity. |
| Proposition 5.4 | [Verified.proposition_5_3](SectionFiveTruncations.lean#L106) | The proof constructs the unique decomposition (5.11), proves both directions with bounded continuous tests in (5.12) and establishes both identities (5.13). |
| Corollary 5.5 | [Verified.corollary_5_4](SectionFiveCriterion.lean#L117) | The criterion (5.15) covers all nonpositive admissible functions, including zero. For $u\in\mathcal F_k(\Omega)$ the limit (5.16) is the total Hessian mass. |

## Which proofs enter the final theorem

[Audit.lean](Audit.lean) checks the dependencies of the original proofs [Verified.theorem_1_1](Hessian/MaximumAll.lean#L29) and [Verified.unique_all](Hessian/MaximumAll.lean#L60). These include the application of Lemma 3.1, the construction of the measures and the two endpoint arguments. The audit checks the projection estimate and the mass estimate used in the direct proof of Lemma 4.3. It rejects a dependency on the classical existence assumption in that proof and in the assembled theorems. The gradient estimate for the alternative argument is checked separately. The uniqueness proof uses the order of total masses.

There are several equivalent forms of the intermediate statements. In particular, the connected proof uses `MatrixPart.dTensor_cubic` in the adapted coordinates, `Growth.matrix_growth` for smooth fields defined on the whole space, and `Step.Data.inputs` with `Descent.descent`. The separately proved versions `Sigma.cubic`, `Growth.matrix_growth_open` and `Step.Data.lower_decay` are convenient for comparison with the manuscript.

## Locality and Section 4

[Model](Hessian/Model.lean) uses quadratic upper tests, the Hessian graph defined by smooth approximation, and extended-real fields. [Locality](Hessian/Locality.lean) derives strict-branch locality from open-set locality for continuous fields, decreasing approximation and the diagonal weighted convergence in [47, Theorem 2.6]. [ApproxLocalization](Hessian/ApproxLocalization.lean) supplies the first two steps on interior patches from the graph and the viscosity hypotheses. The locality proof applies the weighted theorem separately to the positive functions in the difference of exponentials. It also proves invariance under translations from the approximation graph. [Entire](Hessian/Entire.lean) treats the corresponding whole-space statements and converts almost-everywhere information about real representatives to pointwise information.

[Mix](Hessian/Mix.lean) proves the Lipschitz bound and local $L^1$ convergence for the auxiliary function $G$. [Reg.composite_graph](Hessian/SpaceMix.lean#L13) obtains the graph on each negative patch. For Lemma 4.3 a [continuous majorant](Hessian/LipCover.lean) controls differences of the smooth approximants. A [mass estimate](Hessian/LipMass.lean) proves that the majorant and the approximant have the same limit. [Reg.Perron.direct](Hessian/LipDirect.lean#L57) proves almost everywhere constancy and [PaperLiouville](Hessian/PaperLiouville.lean) recovers pointwise constancy.

[Oscillation](Hessian/Oscillation.lean) and [Zoom](Hessian/Zoom.lean) select the dyadic scales and a common subsequence of the centered functions. [Tangent](Hessian/Tangent.lean) proves the differentiation and transfer of measures using closed balls. It constructs the common tangent from the first limiting Hessian measure divided by its positive density. [PoleLimit](Hessian/PoleLimit.lean) identifies the limits of the auxiliary function and all the maxima along the same rescalings. The bounded case uses Lemma 3.1 when the auxiliary measure is carried by the **intersection** of the pole sets. This implies the union condition in that lemma.

[Domain](Hessian/Domain.lean) uses a compact exhaustion of the open set where both fields are negative. It contains every common pole. This avoids choosing a common translation on all of \(\Omega\). [Restriction](Hessian/Restriction.lean), [Extension](Hessian/Extension.lean) and [Transport](Hessian/Transport.lean) justify local restriction, zero extension of the volume representatives and transport of Radon–Nikodym densities, including the singular part. The index starts at zero, so \(t_i=(i+1)/(i+2)\). The supplied alternatives in `PoleData` are now proved directly by `Domain.alternatives`. The older reduction through `TangentWitness` in [Multipliers](Hessian/Multipliers.lean) remains available. The connected proof uses [Recovery](Hessian/Recovery.lean) for Fatou's lemma and the gluing argument.

## The matrix estimate in Lemma 2.5

For a real symmetric matrix \(A\), let \(T_j=D\sigma_{j+1}\) and \(M=DT_j(A)[p\otimes p]\). For every \(j\ge2\) with \(j+1\le n\), under the non-strict inequalities \(\sigma_i(A)\ge0\) for \(1\le i\le j+1\), the formal proof yields
\[
\left(\lambda_{\max}(M)-\frac{\operatorname{tr}M}{n-j}\right)_+^3
\le C_j |p|^4\sigma_{j-2}(A)\sigma_{j-1}(A)\,p\cdot T_j(A)p .
\]
In `Sigma.cubic` the variable named `k` is \(j-2\). The explicit constant in `MatrixPart.cubicConstant` is \(C_j=N(N+\delta)/\delta^4\) with \(N=j+1\) and \(\delta=1/N\). A uniform constant over the finite range in the paper follows by taking the maximum. The first-order estimate, positive semidefiniteness and trace identity have separate proofs.

[Matrix.lean](Hessian/Matrix.lean) defines the symmetric functions by coefficients of \(\det(I+XA)\), proves Newton inequalities, reduces to a diagonal block in coordinates adapted to \(p\), treats the off-diagonal entries, and passes to the closure. [Sigma.lean](Hessian/Sigma.lean) proves the identity with sums of principal minors and the equivalence of the cone conditions. The tensor is defined by polarizing the first variation on rank-one matrices. The derivative of the tensor is taken entry by entry. These statements do not assume the PDE results.

## The descent in Section 3

The field in (3.12) is [Error.scaled](Hessian/Error.lean#L77). The [normalized error](Hessian/Error.lean#L88) uses (3.13). The check [fieldtrace_3_13](Audit.lean#L567) retains its original name and proves both assertions of (3.14) at each point. Lean uses $i=j-1$ and divides both errors by $n-j$. The localized hypothesis (3.15) implies the limits (3.16) of Lemma 3.3 and the conclusion (3.19) of Lemma 3.4.

[Flux](Hessian/Flux.lean) proves the product rule for the field \(B(x)x\) and the radial quadratic bound. [Cutoff](Hessian/Cutoff.lean) proves integration by parts in Euclidean coordinates with the smooth weights
\[
\psi\bigl(m(r^2-\lVert x\rVert^2)\bigr),
\]
where \(\psi\) is nondecreasing, zero on \((-\infty,0]\) and one on \([1,\infty)\). [Growth](Hessian/Growth.lean) derives the inequality for weighted integrals and passes to balls by dominated convergence. [LocalGrowth](Hessian/LocalGrowth.lean) handles a field defined on a neighborhood of the closed ball and an error continuous only on that closed ball. [OpenGrowth](Hessian/OpenGrowth.lean) removes the extra regularity at the outer sphere. The scalar radial flux inequality is derived using cutoffs.

[ClassicalBounds](Hessian/ClassicalBounds.lean) derives the hypotheses of [Step.Data.lower_decay](Hessian/Step.lean#L152) from smooth approximation, the single-function estimates (2.5)–(2.6), monotonicity of the means, and the mixed tensor identities. It computes the Hessian of \(G\) in Euclidean coordinates, proves the energy domination and uniform integral bounds, and uses dominated convergence to identify the local \(L^1\) limit. [Reg.smooth_upper](Hessian/RegWeak.lean#L61) derives the compact upper estimate from the Hessian graph of the composite. [Error](Hessian/Error.lean) and [Divergence](Hessian/Divergence.lean) handle the spectral and divergence errors. [Descent](Hessian/Descent.lean) and [Step](Hessian/Step.lean) give the induction down to order zero and constancy of the quotient. The index in `Step` is \(i=j-1\).

## Section 5

The manuscript numbers the results following Remark 5.2 as Propositions 5.3 and 5.4 and Corollary 5.5. Lean retains the earlier names `proposition_5_2`, `proposition_5_3` and `corollary_5_4`, respectively.

### 5.1 Proof of Theorem 1.4

[SectionFive.lean](SectionFive.lean) uses the maximum inequality of Theorem 1.2 in the proof of Proposition 5.3. It specializes Lemma 5.1 to the constructed measure. For (5.6) the infimum is the lattice infimum of two measures. Lean's subtraction of nonnegative measures represents the positive part of their difference. The estimate is then applied at a sequence of positive levels tending to zero. A single strictly convex quadratic detects Lebesgue null sets and pointwise recovery proves comparison. [AuditSectionFive.lean](AuditSectionFive.lean) checks that this proof of uniqueness uses (5.6) and is independent of the previously assembled uniqueness theorem.

[Quadratic](Hessian/Quadratic.lean) proves admissibility and computes the density of the quadratic tests for comparison and capacity. [Homogeneity](Hessian/Homogeneity.lean) derives the constant and scaling laws from the graph. [BoundaryApprox](Hessian/BoundaryApprox.lean) constructs ordered approximants equal off compact sets. [BoundaryMass](Hessian/BoundaryMass.lean) passes to the limit using compact superlevel sets of \(\min(1,-t\zeta)\) and the uniform mass bound. [Boundary](Hessian/Boundary.lean) derives the sign of the boundary class by comparison and local \(L^1\) convergence, and combines these arguments into Lemma 5.1.

[Comparison](Hessian/Comparison.lean) and [Dirichlet](Hessian/Dirichlet.lean) prove the comparison statements. [Levels](Hessian/Levels.lean), [Truncation](Hessian/Truncation.lean) and [Equivalence](Hessian/Equivalence.lean) handle level concentration, mass preservation, and recovery of the singular part. For Remark 5.2, [boundary_of_barriers](Hessian/Existence.lean) proves the implication from bounded masses to membership in (5.3), and [SectionFiveBounds](SectionFiveBounds.lean) proves the limit in (5.4). The converse uses Lemma 5.1 and finiteness of the mass. The supremum identity follows from the limit and (5.2). The Lean index starts at zero, so $m=j+1$.

### 5.2 Characterizations in terms of truncations and capacity

[SectionFiveParts](SectionFiveParts.lean) constructs the unique diffuse and singular parts for Borel sets. [SectionFiveNarrow](SectionFiveNarrow.lean) identifies local weak convergence plus convergence of total masses along every sequence of positive levels tending to infinity with convergence against all bounded continuous real functions as $\ell\to\infty$. [SectionFiveTruncations](SectionFiveTruncations.lean) combines these results for Proposition 5.4.

[SectionFiveSign](SectionFiveSign.lean) proves that a nonpositive admissible function is strictly negative or identically zero. In [SectionFiveCriterion](SectionFiveCriterion.lean) the converse in Corollary 5.5 uses the negative solution with datum $\mathrm dx$ from Theorem 1.4(ii). The proof applies (5.16) to $\max\{u,iv\}$ before passing to $u$ by closure of the boundary class.

## Earlier reductions and separate questions

The earlier [Verified.truncations](Hessian/Verified.lean#L115) and [Verified.unique_truncated](Hessian/Verified.lean#L122) take a decomposition as input. The earlier [Verified.capacity_limit](Hessian/Verified.lean#L129) and [Verified.capacity_converse](Hessian/Verified.lean#L142) use strict negativity, and the [converse](Hessian/Capacity.lean) assumes an exhaustion of finite Hessian mass. The current statements above discharge these restrictions. The former remark on measurable representatives was removed. The current Proposition 5.4 starts with a nonpositive $u\in\Phi^k(\Omega)$.

**Reference [46, Theorem 3.2].** [Classical comparison and uniqueness](Hessian/TW10General.lean) and [quadratic boundary values on balls](Hessian/UnitQuadratic.lean) are proved. The [unit-ball envelope](Hessian/UnitPerron.lean) solves the viscosity problem with constant right-hand side one. Its interior smoothness for arbitrary smooth boundary values would prove [ClassicalBall.unit](Hessian/UnitDirichlet.lean). This special case and the full classical existence theorem remain separate from the assembled proofs.

## Stability and existence in Theorem 1.4

The [stability guide](STABILITY.md) explains the direct capacity estimate for $k>1$, the separate argument for $k=1$, the compactness theorem on open sets, and the identification of the limit. [Verified.Paper.stability_1_4](Stability.lean#L92) constructs a unique solution when the datum is a local weak limit of the indicated sequence of Hessian measures. No solvability theorem on a larger ball is assumed.

The [direct proof of existence](NONLINEAR.md) establishes the weak equation with density one on the unit ball, then uses the resulting [mass estimate](ExistGain.lean) to handle arbitrary smooth densities of compact support on the original domain. [The earlier reductions](EXISTENCE.md) to polynomial or smooth classical solvability and [the exhaustion argument](Hessian/Existence.lean) remain separate.

## Reproducing the checks locally

Run `./verify` in this directory for a full rebuild and kernel replay. The script uses Python 3, Lean 4.36.0 and the prebuilt local mathlib checkout at commit `5198cccbd08903b21c25f2438420d2548117b13c`. The paths are configured in [check](check). Override them with `LEAN_BIN` and `MATHLIB_ROOT` if needed. The script never fetches packages. It builds in a fresh temporary directory, treats warnings as errors, runs [Audit.lean](Audit.lean), [AuditSectionFive.lean](AuditSectionFive.lean), [AuditStability.lean](AuditStability.lean), [AuditExistence.lean](AuditExistence.lean) and [AuditTruncations.lean](AuditTruncations.lean), and replays the local proof modules using Lean's own kernel with their imports. This replay uses the same kernel as the build. Independent mathematical review remains necessary.

The [current record](reference-update.log) includes the axiom checks for the six aliases in `Hessian.Verified.Paper`. The earlier [core log](verification.log) and [Section 5 log](section-5.log) record the toolchain, audited declarations, representative theorem types, replayed modules, and SHA-256 checksums of the sources and manuscript. The audit rejects local axioms, unsafe declarations and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of a theorem remain visible in its type and are not counted as axioms. The two checks used the same clean build. The [stability check](stability.log) rebuilds all application modules against the existing core. The [existence check](existence.log) uses the previously compiled core and stability modules. Run `./verify-existence` to rebuild and replay the 49 existence modules. The theorem count includes compiler-generated auxiliaries. Several declarations can belong to one paper result.

With the local modules compiled, run `./check AuditTruncations.lean` to check the six additional Section 5 modules and print the types and axioms for the limit in (5.4), Proposition 5.4 and Corollary 5.5. The audit excludes dependencies on the earlier conditional reductions. Run `./verify-section-five` to reproduce the [current Section 5 log](section-five-current.log). It checks the hashes of the earlier sources, reuses the compiled dependencies and rebuilds and replays the six additional modules.
