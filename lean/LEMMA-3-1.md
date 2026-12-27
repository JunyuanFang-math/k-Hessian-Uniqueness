# Lean verification of Lemma 3.1

[Verified.lemma_3_1](Hessian/RegLemma.lean#L29) proves the following statement for every $1\le k\le n$. Let $U,V\in\Phi^k(\mathbb R^n)$ be strictly negative. Suppose that
\[
 \mu_k[G(U,V)]\big(\{U+V>-\infty\}\big)=0. \tag{3.3}
\]
Then there exists a constant $c>0$ such that $U(x)=cV(x)$ for every $x\in\mathbb R^n$.

The assumptions in the Lean statement are the range of $k$, [viscosity admissibility of both functions](Hessian/EstPhi.lean), strict negativity of each function and (3.3). The [measure](Hessian/EstGraph.lean) is the one constructed by smooth approximation. The proof establishes admissibility of the composite and invokes the existence theorem for its Hessian measure.

## Why the approximation works at poles

[Reg.whole_approximation](Hessian/RegRadial.lean#L73) proves the statement before (3.5). A single smooth nonnegative radial kernel of integral one works for both functions. The scale at index $m$ is $1/(m+1)$. The [cone argument](Hessian/RegKernel.lean) applies on every compact neighborhood of a translated kernel support. To compare the averages at any two scales, it suffices to approximate the original function on the larger closed ball. [Reg.mean_mono](Hessian/RegMean.lean#L105) passes this comparison to the limit. Together with upper semicontinuity, the lower bound for the averages yields pointwise convergence.

There is also a useful weaker starting point. Suppose $U_m<0$ are smooth $k$-convex functions decreasing to $U$ almost everywhere for Lebesgue measure. Let $x$ be a pole of the upper semicontinuous representative $U$. Given $b\in\mathbb R$, there exists $r>0$ such that $U<b-1$ on $B_r(x)$. Since $|U_m|\le |U|$ almost everywhere and $U\in L^1_{\mathrm{loc}}$, it follows from the submean inequality and dominated convergence that
\[
 \limsup_{m\to\infty}U_m(x)
 \le \lim_{m\to\infty}\frac{1}{|B_r|}\int_{B_r(x)} U_m(y)\,\mathrm dy
 =\frac{1}{|B_r|}\int_{B_r(x)}U(y)\,\mathrm dy
 \le b-1 .
\]
Thus $U_m(x)\to-\infty$. [Conditional.at_pole](Hessian/RegPole.lean) proves this implication using the [submean inequality](Hessian/RegSubmean.lean). The same argument applies to $V_m$.

## Where (3.3) enters the proof

For a compact set $K$ and $t>0$, the decreasing compact sets $K\cap\{W_i\ge-t\}$ have intersection $K\cap\{U+V\ge-t\}$. The latter is contained in $\{U+V>-\infty\}$. This is where the proof of Lemma 3.1 uses (3.3). In particular, it suffices that $W_m$ tend to $-\infty$ at every point of $\{U=-\infty\}\cup\{V=-\infty\}$. A Lebesgue null set may carry the Hessian measure.

[Reg.smooth_upper](Hessian/RegWeak.lean#L61) proves the required compact upper bound for the smooth measures using the graph of $G(U,V)$. [Reg.on_space](Hessian/RegDescent.lean#L92) combines the two approximations, proves proportionality almost everywhere and uses [recovery of representatives](Hessian/ApproxOrder.lean) in both directions to obtain pointwise equality.

## One step in the induction

For $2\le k\le n/2$, [fieldtrace_3_13](Audit.lean#L567) checks (3.14) for the matrix $X_m$ in (3.12). The Lean name retains the earlier equation number. The [divergence estimate](Hessian/Divergence.lean) and the [spectral estimate](Hessian/Error.lean) establish (3.16), where $\mathcal{E}_m$ is defined in (3.13). In Lemma 3.4, [Step.Data.lower_decay](Hessian/Step.lean#L152) combines these estimates with the growth bound (3.20) to pass from the localized hypothesis (3.15) to (3.19) on a ball containing the chosen compact set.

## The three ranges

| Range | Argument in Lean |
|---|---|
| $k=1$, $2k\le n$ | [Pair.gradient_one](Hessian/RegOne.lean#L24) splits the order-zero energy at level $t$ and uses the compact upper bound for the tail. |
| $2\le k\le n/2$ | [Pair.bounds](Hessian/ClassicalBounds.lean#L580) supplies the bounds for the two errors. [Step.Data.proportional](Hessian/Step.lean#L191) uses the [descent](Hessian/Descent.lean) to reach order zero. |
| $k>n/2$ | [Reg.constant_large](Hessian/RegLarge.lean#L108) proves constancy by a radial barrier. The manuscript uses the interior Hölder estimate of Trudinger and Wang. |

Two details of the formal proof may be useful when reading the manuscript.

* **The admissibility of $G$.** For $a,b<0$ and $t\in\mathbb R$,
  \[
   \big(1+(1-t)^2\big)a+(1+t^2)b-G(a,b)
   =\frac{\big((a+b)t-a\big)^2}{a+b}\le0.
  \]
  At a finite upper contact, take $t=a/(a+b)$ at the contact point. The same test touches the corresponding positive linear combination from above. [Reg.composite_phi](Hessian/RegMix.lean#L157) uses this identity and treats the poles separately.
* **The range $k>n/2$.** Let $0<\beta<2-n/k$ and $\varepsilon>0$. For any $y$, the function $U(x)-\varepsilon|x-y|^\beta$ attains a finite maximum. If it were attained at $x\ne y$, the corresponding upper test would have strictly negative $k$-Hessian by the [radial derivative formula](Hessian/RegPower.lean) and the [rank-one computation](Hessian/RegPowerCone.lean). Hence the maximum is attained at $y$. Letting $\varepsilon\to0^+$ proves constancy. This argument verifies the conclusion needed here without formalizing the full Hölder estimate.

## Relation to Theorem 1.2

[Reg.rigidity](Hessian/RegZoom.lean#L36) applies the proved Lemma 3.1 in the rescaling argument. The [Section 4 guide](SECTION-4.md) explains the construction of the limits and the direct proof of Lemma 4.3 in [Appendix B of the companion](../alternative-proofs-and-lean/alternative-proofs.pdf). The [audit](Audit.lean) checks that the assembled maximum and uniqueness theorems depend on the full statement of Lemma 3.1.
