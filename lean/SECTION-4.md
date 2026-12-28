# Section 4 in Lean

## What Lean proves

For every $1\le k\le n$, [the formalization](Hessian/MaximumAll.lean) proves Theorems 1.1 and 1.2 as well as uniqueness in the class of Definition 1.3. As in Section 4, we first establish the maximum inequality (Theorem 1.2) and then deduce comparison (Theorem 1.1).

The proof of Lemma 4.3 in the paper uses [35, Theorem 3.2] to construct two smooth replacements. The [direct proof](LIOUVILLE-STRATEGY.md) in [Appendix B of the companion](../alternative-proofs-and-lean/alternative-proofs.pdf) uses smooth approximation, a continuous majorant and the local measure identities. Classical smooth existence in [35] remains a separate question in Lean. The declarations retain their original names after the change in the order of Lemmas 4.2 and 4.3. We discuss Lemma 4.3 before Lemma 4.2 because its conclusion is used there.

| Manuscript | Lean declaration | Scope |
|---|---|---|
| Lemma 4.1 | [Verified.lemma_4_1](Hessian/SectionFour.lean#L54) | Common scales, centered limits, normalization and growth |
| Lemma 4.2 | [Verified.lemma_4_3_limits](Hessian/SectionFour.lean#L79) and [Verified.lemma_4_3](Hessian/SectionFour.lean#L110) | Tangent measure, transfer and nonvanishing |
| Lemma 4.3 | [Verified.lemma_4_2](Hessian/PaperLiouville.lean#L60) | Pointwise constancy for $2\le k\le n$ with sublinear mean growth |
| (4.10) | [Verified.sharp_middle](Hessian/SectionFour.lean#L136) | At most one exceptional multiplier at almost every common pole |
| Theorem 1.2, (1.3) | [Verified.Paper.theorem_1_2](Hessian/MaximumAll.lean#L29) | Local maximum inequality for a common lower bound of the two Hessian measures |
| Theorem 1.1 | [Verified.Paper.theorem_1_1](Hessian/MaximumAll.lean#L42) and [Verified.Paper.unique_trace](Hessian/MaximumAll.lean#L50) | Comparison under the boundary inequality and uniqueness for the pointwise data in (1.2) |
| Uniqueness in Theorem 1.4(ii) | [Verified.unique_all](Hessian/MaximumAll.lean#L60) | Pointwise equality in $\mathcal F_k(\Omega)$ for a common Hessian measure |

## Lemma 4.1

In the manuscript $u,v$ are defined on $\Omega$. Let $B\Subset\Omega$ be a fixed ball and let $x\in\mathcal S\cap B$, where $\mathcal S=\{x\in\Omega:u(x)=v(x)=-\infty\}$. Let $r_0>0$ be such that $\overline B_{r_0}(x)\subset B$. The rescalings are defined on any given $B_R(0)$ for all sufficiently large $m$. This is why the limits in (4.2) are defined on $\mathbb R^n$.

[Oscillation.scales](Hessian/Oscillation.lean) selects dyadic radii using the oscillation of the pair. [Zoom.extract](Hessian/Zoom.lean) selects a common subsequence. The fields `s` and `t` in the Lean profile correspond to the strictly decreasing radii $r_m$ and the positive numbers $N_m=\Psi(r_m)$, respectively. The proof uses no monotonicity of $N_m$. The fields `f` and `g` represent the limits $\widetilde u$ and $\widetilde v$ in (4.2). The fields `m` and `n` record the constants $c_m=-(u_m)_{B_1}$ and $d_m=-(v_m)_{B_1}$ introduced after (4.11). The normalized unit-ball means of the two limits are zero and the sum of the means of their absolute values is one. The estimate in (4.3) for $R\ge1$ holds for arbitrary real radii.

In the volume integrals we use locally integrable real representatives of the rescaled functions. At a pole the statement uses an upper semicontinuous extended-real representative. This distinction matters since the common measure may charge a set of Lebesgue measure zero. The assumption on the representative implies divergence of the means by [pole_means](Hessian/Oscillation.lean).

[Reg.onBall](Hessian/Window.lean#L16) expresses the local smooth approximation criterion on smaller balls. [Reg.window_chart](Hessian/WindowChart.lean#L68) proves this criterion for the transported graph. The [scaling law](Hessian/WindowScale.lean) includes the change of variables for the Hessian measure. [Reg.zoom_theory](Hessian/WindowTheory.lean#L18) combines the following steps.

1. [Select smooth approximants](Hessian/WindowSelect.lean) on increasing balls. A bound for radial means and a countable selection argument yield a [locally Cauchy subsequence](Hessian/WindowCompact.lean).
2. [Pass to a common locally integrable limit](Hessian/WindowTransfer.lean) by completeness on each ball. [Closure](Hessian/WindowClosure.lean) identifies an admissible representative using the upper limit and the submean inequality.
3. [Identify the limiting Hessian measure](Hessian/WindowVague.lean) against continuous compactly supported tests. The approximating sequence may depend on the test, since its limit is already determined by the representative.

## Lemma 4.3. The Liouville lemma

For $2\le k\le n$, [Reg.Perron.direct](Hessian/LipDirect.lean#L57) proves almost everywhere constancy under the $o(R)$ hypothesis. [Reg.constant_of_real](Hessian/BallLiouville.lean#L45) recovers the value at every point. [Verified.lemma_4_2](Hessian/PaperLiouville.lean#L60) expresses the result for $\Phi^k(\mathbb R^n)$. The [proof guide](LIOUVILLE-STRATEGY.md) links the estimates in Lemma B.1 and the proof of Lemma 4.3 in Appendix B to the Lean code.

### What is proved for [35, Theorem 3.2]

The classical result of Caffarelli, Nirenberg and Spruck is stated in Trudinger and Wang, [*Hessian measures II*, Theorem 3.2, p. 587](https://maths-people.anu.edu.au/~wang/publications/1-Hessian-Measure2.pdf#page=9). The following parts are formalized independently.

- [TW10.ordered_data](Hessian/TW10General.lean#L110) and [TW10.uniqueness](Hessian/TW10General.lean#L126) prove comparison and uniqueness for admissible $C^2$ solutions continuous up to the boundary of a bounded open set. The right-hand sides may vary with the point.
- [Reg.quadratic_dirichlet](Hessian/UnitQuadratic.lean#L97) constructs a classical solution on a ball for the trace of a quadratic polynomial and any nonnegative constant right-hand side.
- [Reg.Perron.dirichlet](Hessian/UnitPerron.lean#L29) constructs a Lipschitz viscosity solution on the closed unit ball with prescribed smooth trace and $F_k=1$ in the interior. [Reg.Perron.Solution.eq_classical](Hessian/UnitClassical.lean#L131) identifies it with any classical solution. [Reg.Perron.classical_iff](Hessian/UnitPerron.lean#L44) reduces classical solvability for these data to interior smoothness of the envelope. For arbitrary smooth traces that regularity step is still missing.

### The classical argument with smooth replacements

[Reg.lemma_4_2_classical](Hessian/BallLiouville.lean#L77) retains a separate conditional proof. [Reg.ClassicalBall.unit](Hessian/UnitDirichlet.lean) asks for a special case of the smooth Dirichlet theorem. For each $f\in C^\infty(\mathbb R^n)$ there should exist an admissible $p\in C^\infty(B_1)\cap C(\overline B_1)$ satisfying
\[
 F_k[p]=1\quad\text{in }B_1,\qquad p=f\quad\text{on }\partial B_1.
\]
[ClassicalBall.dirichlet](Hessian/UnitDirichlet.lean) rescales this hypothesis to $B_R$ with any positive constant right-hand side $c$. One takes boundary data $f(Ry)/(R^2 c^{1/k})$ on the unit sphere and multiplies the resulting solution evaluated at $x/R$ by $R^2 c^{1/k}$. The second Dirichlet problem in the manuscript can be avoided by the following estimate.

Let $p,w$ be smooth admissible functions on $B_R$, continuous up to the boundary, with $p=w$ on $\partial B_R$. Suppose $F_k[p]$ is integrable. For $k\ge2$, [Reg.pair_mass](Hessian/PairMass.lean#L15) proves
\[
 \left(\int_{B_R}(w-p)_+\,dx\right)^k
 \le C(n,k,R)\int_{B_R}F_k[p]\,dx.
\]
For $t>0$, let $a=t/(R^2+1)$ and $q(x)=a(|x|^2-R^2-1)$. Then $w+q<p$ on the boundary and $w+q>p$ wherever $w-p>t$. The function $\max\{p,w+q\}$ agrees with $p$ outside a compact subset. By mass balance, locality on the strict branch and superadditivity, it follows that
\[
 (2a)^k\binom nk\,|\{w-p>t\}|
 \le \int_{B_R}F_k[p]\,dx.
\]
The [tail estimate](Hessian/PairTail.lean) uses only the local properties in Section 2. In particular it does not use Theorem 1.2. [Summation over dyadic levels](Hessian/BallLayer.lean) proves the displayed integral bound. The restriction $k>1$ ensures convergence.

For the mollifications $h_\ell$ of $h$, local weak convergence to zero implies $\int_{B_R}F_k[h_\ell]\,dx\to0$. Let $p_\ell$ have boundary values $h_\ell$ and $F_k[p_\ell]=1/(\ell+1)$, where Lean starts the index at zero. Apply the estimate first to $(h_\ell,p_\ell)$ and then to $(p_\ell,h_\ell)$. The integrals of both positive parts tend to zero, so $p_\ell\to h$ in $L^1(B_R)$. Both the comparison argument with additional Dirichlet solutions and this version are proved in [Theory.replacement](Hessian/Liouville.lean). The [conditional argument](Hessian/BallLiouville.lean) selects the latter.

### Interior gradient estimate

The estimate has been proved in Lean for the positive constant data used above. We give the argument to indicate where positivity enters.

Let $\overline B_r(a)$ be contained in the smooth domain, let $|p|\le M$ on this ball with $M>0$, and write $f=p+2M$, $\eta(y)=r^2-|y-a|^2$. Consider a maximum of
\[
 \eta |Df|+\frac{2r}{M}f^2.
\]
The boundary contribution is at most $18rM$. If $r^2|Df(a)|>18rM$, a [maximizer](Hessian/GradientSelect.lean) $x$ is interior and $s=|Df(x)|>0$. With $v=Df(x)$ held fixed, $d=\partial_v f$ and $b=2rs/M$, the function $\eta d+b f^2$ has a local maximum at $x$. There $d=s^2$ and
\[
 \eta Dd=-s^2D\eta-2bfDf.
\]
In particular $D^2f[v,v]\le0$ since $|D\eta|\le2r$ and $f\ge M$. For $A=D^2 f(x)$, $T=T_{k-1}(A)$ and $P=\sigma_{k-1}(A)$, the [matrix bounds](Hessian/GradientMatrix.lean) imply
\[
 P>0,\qquad \langle Tv,v\rangle\ge P|v|^2.
\]
Here $\sigma_k(A)>0$ is used to establish strict positivity of $P$.

Since $F_k[f]$ is constant, it follows by [differentiation](Hessian/GradientLinear.lean) that $T:D^2d=0$. Applying the linearized operator at the maximum and using the [product rule](Hessian/GradientProduct.lean), we obtain
\[
 0\ge s^2 T:D^2\eta+2\langle T D\eta,Dd\rangle
       +2b\big(f\,T:A+\langle Tv,v\rangle\big).
\]
The stationarity identity implies $\eta|\partial_i d|\le14rs^2$. By the [cutoff estimate](Hessian/GradientCutoff.lean), the [bounds on the mixed terms](Hessian/GradientBalance.lean) and $T:A\ge0$, it follows that
\[
 2bPs^2\eta\le58n^3Pr^2s^2.
\]
Consequently $\eta s\le15n^3rM$, and [Gradient.local_gradient](Hessian/GradientLocal.lean) yields $|Dp(a)|\le (15n^3+18)M/r$.

To replace the supremum by the mean, [Gradient.mean_bound](Hessian/GradientMean.lean) maximizes $(R-|x|)^n|p(x)|$. At a positive maximum, the local derivative estimate bounds the variation on a ball of radius comparable to $R-|x|$. Integration over that ball and a second application of the derivative estimate yield the claimed bound on $B_{R/2}$. [Gradient.transfer](Hessian/GradientTransfer.lean) passes to the coordinates of the rescaling argument.

The [limit argument](Hessian/Liouville.lean) uses almost everywhere convergence along a subsequence on each ball and the mean value inequality. Finally [Reg.constant_of_real](Hessian/BallLiouville.lean#L45) recovers pointwise constancy, including at any initially possible poles.

## Lemma 4.2 and the maximum inequality

[Good.one_le](Hessian/GoodDensity.lean) proves $f_u(x)\ge1$ at each differentiation point under the domination hypothesis, as in (4.6). The formalization uses closed balls for differentiation, including eventual positivity of their mass. At points of the support, open and closed balls give the same zero limit for the variation ratio by approximation in the radius. The almost everywhere property for the closed balls is proved directly in [Tangent.ae_good](Hessian/Tangent.lean).

For the rescaled measures in (4.8), the first identity in (4.9) gives $\beta=f_u(x)^{-1}\mu_k[\widetilde u]$. [Good.of_dominating](Hessian/Tangent.lean#L256) and [Good.transfer](Hessian/Tangent.lean#L242) identify the limits along the same scales for the common measure and for every other differentiating measure. These conclusions hold even if $\beta=0$. If $\beta=0$, both limiting Hessian measures vanish. By Lemma 4.3 both functions are constant. Their means force both constants to be zero, contradicting the unit normalization (4.3) in Lemma 4.1. The formal proof uses [direct_on_unit](Hessian/LipDirect.lean) for this step.

[Domain.canonical_chart](Hessian/SectionFour.lean) provides the original and restricted coordinate charts. [Reg.entire](Hessian/BallLiouville.lean#L24) supplies the whole-space measure laws. [Reg.composite_graph](Hessian/SpaceMix.lean#L13) applies the admissibility proof for $G$ on each negative patch. [Domain.sharp](Hessian/Domain.lean) treats the bounded and unbounded alternatives for $c_m+d_m$. The proof takes the rescaling limit with $i$ fixed. The exceptional index may depend on the point. The [Fatou argument](Hessian/Recovery.lean) then passes to the limit in $i$.

For $k=1$, [Verified.maximum_one](Hessian/LinearMaximum.lean#L139) uses a common mollifier and a smooth maximum preserving the common lower bound on the Laplacians. For $2k>n$, [Verified.no_poles_large](Hessian/LargeMaximum.lean#L64) excludes poles by a local radial barrier. In both cases [Verified.maximum_endpoints](Hessian/MaximumAll.lean#L35) has no extra PDE premise.

## Comparison and uniqueness

[DirectComparison](Hessian/DirectComparison.lean) proves comparison from the maximum inequality. [TraceCollar](Hessian/TraceCollar.lean) derives the collar condition from coincident finite boundary limits. The proof of [Verified.Paper.unique_trace](Hessian/MaximumAll.lean#L50) applies comparison in both directions.

For the weak zero boundary class, [Verified.unique_all](Hessian/MaximumAll.lean#L60) uses the proved order of total masses. A second proof, [Verified.unique_via_capacity](SectionFive.lean#L123), uses the capacity estimate (5.6) and two applications of Proposition 5.3. Both proofs establish pointwise equality of two members of $\mathcal F_k(\Omega)$ with the same Hessian measure. The [stability assertion](STABILITY.md) is also proved. [Existence for arbitrary data](EXISTENCE.md) is proved for $1\le k\le n$ by a [constant-density construction](NONLINEAR.md). See the [verification plan](PLAN.md).

## How to check the scope

The [audit](Audit.lean) prints the types of the statements, the smooth input, and the profile. It checks dependencies of the assembled theorems and rejects any local axiom or proof relying on an unexpected axiom. Explicit mathematical hypotheses appear in the theorem types. A successful axiom check alone cannot discharge them. The [current audit](reference-update.log) includes the aliases for Theorems 1.1 and 1.2. The [earlier verification log](verification.log) records the original build and kernel replay. The [file check](notation-check.log) records an earlier manuscript version. Its numbering predates the current order of Theorems 1.1 and 1.2.
