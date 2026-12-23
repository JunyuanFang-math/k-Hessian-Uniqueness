# A direct proof of Lemma 4.3

[Section 4](SECTION-4.md) · [Lean statement](Hessian/PaperLiouville.lean)

For $2\le k\le n$, [Verified.lemma_4_2](Hessian/PaperLiouville.lean) proves that if $h\in\Phi^k(\mathbb R^n)$, $\mu_k[h]=0$ and the average of $|h|$ over $B_R$ is $o(R)$, then $h$ is constant everywhere. The proof constructs a continuous majorant of each smooth approximant. Two estimates suffice. One controls the difference of values at distinct points, and the other forces the majorant and the approximant to have the same limit.

The manuscript gives the short proof of Lemma 4.3 using [12, Theorem 3.2] and the direct proof in Appendix B. The separate note and the earlier review copy use the former number, Lemma 4.2, also retained in the Lean declaration names. Estimates (B.1) and (B.2) correspond to (1) and (4) of the note and to $(\ast)$ and $(\ast\ast)$ on pages 12–14 of the review copy. The page numbers below refer to the separate note.

## Page 1. A matrix estimate

Let $H\in\overline\Gamma_k$, $|e|=1$, $e\cdot He\le-a<0$ and $P=I-e\otimes e$. [projection_margin and projection_scaled](Hessian/UnitProjection.lean) prove that $PHP-\varepsilon aI$ is admissible with strictly positive $k$-Hessian for some $\varepsilon=\varepsilon(n,k)>0$. The estimate is uniform in $H$. This permits a small error when differentiating the lower support on page 2.

## Pages 1 and 2. Construction of the majorant

For $f$ smooth and $k$-convex, let $M$ bound the mean of $|f|$ on $B_{3R}$. With the notation of the note, write
\[
 w(x)=\max_{y\in\overline B_{2R}}\{f(y)-p(x,|y-x|)\}.
\]
In Lean the formula is applied to globally smooth approximants. The note needs smoothness only near $\overline B_{3R}$.

| Step in the note | Corresponding formal proof |
|---|---|
| Definition of $p$ | [LipCost](Hessian/LipCost.lean) uses `weight` for $A$ and `bend` for $\lambda$. The size argument passed to these functions is $KM$. |
| Maximum and boundary values | [LipRoof](Hessian/LipRoof.lean) proves attainment. [LipContinuous](Hessian/LipContinuous.lean) treats continuity and agreement with $f$ near the boundary. |
| Estimate (1) | [cover_diff](Hessian/LipCover.lean) follows by using the specified $y$ as a competitor. |
| Localization (2) | [localize](Hessian/LipLocal.lean) bounds the distance to a maximizing point by a small multiple of $R\chi(x)$. |
| Negative second derivative and (3) | [negative_direction](Hessian/LipCurvature.lean) yields $e\cdot D^2f(y)e\le-2\lambda$ when $y\ne x$. The matrix estimate applies to this direction. |
| Admissible support | [projected_contact](Hessian/LipProjected.lean) moves $y$ to $y+P(z-x)$. [proj_D2](Hessian/UnitProjectionMap.lean) computes the compressed Hessian. For $y=x$ one can use $f$ itself. [touch_phi](Hessian/LipMassPhi.lean) passes from lower supports to upper tests. |

The differentiation in the note and the Lean calculation use the same projected point. In the review copy and the note we differentiate the penalty twice. In Lean, [majorant](Hessian/LipMajor.lean) uses a [scalar estimate](Hessian/LipMajorScalar.lean) to bound the penalty from above near the contact by its value plus a linear term and $\varepsilon\lambda|z-x|^2$. Subtracting this upper bound produces a lower support with Hessian $PHP-2\varepsilon\lambda I$. The matrix estimate proves admissibility.

## Page 3. Mass and convergence

[vanishing_mass](Hessian/LipDirect.lean) uses weak convergence on the compact closure of the ball. [touch_layer](Hessian/LipMassLayer.lean) compares $h_m$ with $\max\{h_m,w_m+q_t\}$. Equality of total masses, locality on open sets and addition imply the bound on the level sets. The [dyadic summation](Hessian/BallLayer.lean) in Lean plays the role of the integration in $t$ in the note. This is where $k>1$ is needed. [touch_mass](Hessian/LipMass.lean) proves (4), and [cover_control](Hessian/LipCover.lean) combines the local construction with this bound. The proof uses no maximum inequality on a common pole set.

[limit_on_ball and limit_constant](Hessian/LipLimit.lean) pass to a common almost everywhere limit on each ball and then use a countable family of radii. [Reg.Perron.direct](Hessian/LipDirect.lean) concludes almost everywhere constancy. [Reg.constant_of_real](Hessian/BallLiouville.lean) recovers the extended-real representative everywhere by ball averages.

In [Lemma 4.2](Hessian/SectionFour.lean), the normalization (4.3) excludes two constant centered limits. [direct_on_unit](Hessian/LipDirect.lean) therefore excludes a zero tangent measure. The [dependency audit](Audit.lean) checks that the assembled proof is independent of classical smooth Dirichlet existence. The [classical argument](Hessian/BallLiouville.lean) called `Reg.lemma_4_2_classical` retains that assumption.
