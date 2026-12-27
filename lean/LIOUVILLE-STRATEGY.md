# A direct proof of Lemma 4.3

[Verification plan](PLAN.md) · [Lemma B.1 in Lean](Hessian/LipCover.lean) · [Section 4](SECTION-4.md) · [Lean statement](Hessian/PaperLiouville.lean#L60)

For $2\le k\le n$, [Verified.lemma_4_2](Hessian/PaperLiouville.lean#L60) proves that if $h\in\Phi^k(\mathbb R^n)$, $\mu_k[h]=0$ and the average of $|h|$ over $B_R$ is $o(R)$, then $h$ is constant everywhere. The proof constructs a continuous majorant of each smooth approximant. Two estimates suffice. One controls the difference of values at distinct points, and the other forces the majorant and the approximant to have the same limit.

The short proof of Lemma 4.3 in Section 4 uses [46, Theorem 3.2]. The direct proof in [Appendix B of the companion](../alternative-proofs-and-lean/alternative-proofs.pdf) relies on (B.1) and (B.2) of Lemma B.1. The Lean declaration names retain the earlier numbering of the Liouville lemma as Lemma 4.2.

## A matrix estimate

Let $H\in\overline\Gamma_k$, $|e|=1$, $e\cdot He\le-a<0$ and $P=I-e\otimes e$. [projection_margin and projection_scaled](Hessian/UnitProjection.lean) prove that $PHP-\varepsilon aI$ is admissible with strictly positive $k$-Hessian for some $\varepsilon=\varepsilon(n,k)>0$. The estimate is uniform in $H$. This permits a small error when estimating the Hessian of the penalty.

## Construction of the majorant in Lemma B.1

For $f$ smooth and $k$-convex, let $M$ bound the mean of $|f|$ on $B_{3R}$. As in Lemma B.1, we write
\[
 w(x)=\max_{y\in\overline B_{2R}}\{f(y)-p(x,|y-x|)\}.
\]
In Lean the formula is applied to globally smooth approximants. Lemma B.1 requires smoothness only near $\overline B_{3R}$.

| Step in Lemma B.1 | Corresponding formal proof |
|---|---|
| Definition of $p$ | [LipCost](Hessian/LipCost.lean) uses `weight` for $A$ and `bend` for $\lambda$. The size argument passed to these functions is $KM$. |
| Maximum and boundary values | [LipRoof](Hessian/LipRoof.lean) proves attainment. [LipContinuous](Hessian/LipContinuous.lean) treats continuity and agreement with $f$ near the boundary. |
| Estimate (B.1) | [cover_diff](Hessian/LipCover.lean) follows by using the specified $y$ as a competitor. |
| Localization of a maximizer | [localize](Hessian/LipLocal.lean) bounds the distance to a maximizing point by a small multiple of $R\chi(x)$. |
| Negative second derivative and (B.3) | [negative_direction](Hessian/LipCurvature.lean) yields $e\cdot D^2f(y)e\le-2\lambda$ when $y\ne x$. The matrix estimate applies to this direction. |
| Admissible support | [projected_contact](Hessian/LipProjected.lean) moves $y$ to $y+P(z-x)$. [proj_D2](Hessian/UnitProjectionMap.lean) computes the compressed Hessian. For $y=x$ one can use $f$ itself. [touch_phi](Hessian/LipMassPhi.lean) passes from lower supports to upper tests. |

Both proofs use the same projected point. In Appendix B we differentiate the penalty twice. In Lean, [majorant](Hessian/LipMajor.lean) uses a [scalar estimate](Hessian/LipMajorScalar.lean) to bound the penalty from above near the contact by its value plus a linear term and $\varepsilon\lambda|z-x|^2$. Subtracting this upper bound produces a lower support with Hessian $PHP-2\varepsilon\lambda I$. The matrix estimate proves admissibility.

## Mass and convergence

[vanishing_mass](Hessian/LipDirect.lean) uses weak convergence on the compact closure of the ball. [touch_layer](Hessian/LipMassLayer.lean) compares $f$ with $v_t=\max\{f,w+q_t\}$ as in Lemma B.1. The level set bound follows from (2.3) of Lemma 2.2, locality and (2.1). The [dyadic summation](Hessian/BallLayer.lean) in Lean corresponds to the sum over the levels $2^i s$ in Appendix B. This is where $k>1$ is needed. [touch_mass](Hessian/LipMass.lean) proves (B.2), and [cover_control](Hessian/LipCover.lean) combines the local construction with this bound. The proof uses no maximum inequality on a common pole set.

[limit_on_ball and limit_constant](Hessian/LipLimit.lean) pass to a common almost everywhere limit of $h_\ell$ and $\widehat h_\ell$ on each ball and then use a countable family of radii. [Reg.Perron.direct](Hessian/LipDirect.lean#L57) concludes almost everywhere constancy. [Reg.constant_of_real](Hessian/BallLiouville.lean#L45) recovers the extended-real representative everywhere by ball averages.

In [Lemma 4.2](Hessian/SectionFour.lean), the normalization (4.3) excludes two constant centered limits. [direct_on_unit](Hessian/LipDirect.lean) therefore excludes a zero tangent measure. The [dependency audit](Audit.lean) checks that the assembled proof is independent of classical smooth Dirichlet existence. The [classical argument](Hessian/BallLiouville.lean) called `Reg.lemma_4_2_classical` retains that assumption.
