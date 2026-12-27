# Existence in Theorem 1.4(ii)

[Theorem in Lean](ExistDirect.lean#L32) · [Both parts of Theorem 1.4](ExistenceResults.lean#L52) · [Current audit](reference-update.log)

Let $1\le k\le n$ and let $\Omega$ be a bounded $k$-hyperconvex domain. For every finite nonnegative Radon measure $\mu$ in $\Omega$, the theorem asserts that there exists a unique $u\in\mathcal F_k(\Omega)$ with $\mu_k[u]=\mu$.

The proof follows the reduction in [Appendix C of the companion](../alternative-proofs-and-lean/alternative-proofs.pdf) to Lemma C.2 for nonnegative smooth data with compact support. We expand on the modified local replacement argument outlined there. **On a ball $B\Subset\Omega$ it suffices to solve the equation with a positive constant right-hand side $c\ge\sup_B f$.** The estimate needed on $B$ is an upper bound for the total mass of a suitable competitor. This allows us to use a weak solution with constant density. The classical Dirichlet theorem cited in Appendix C is a separate result.

## 1. Why a constant density suffices

Let $0\le f\in C_c^\infty(\Omega)$. As in Appendix C, choose a negative quadratic $q$ with $F_k[q]\ge f$ and the negative continuous $k$-convex exhaustion $\zeta$ in (5.1). For $L$ sufficiently large, $b=\max\{q,L\zeta\}$ agrees with $q$ near $\operatorname{supp} f$ and tends to zero at the boundary. Let $\mathcal W$ be the class of continuous $k$-convex functions $w$ such that $b\le w\le0$ and $\mu_k[w]\ge f\,\mathrm dx$. In particular $b\in\mathcal W$. Choose $w_j\in\mathcal W$ such that
\[
 \int_\Omega(-w_j)\,\mathrm dx\longrightarrow m
 =\inf_{w\in\mathcal W}\int_\Omega(-w)\,\mathrm dx.
\]
By local compactness, a subsequence converges in $L^1_{\mathrm{loc}}$ to $v\in\Phi^k(\Omega)$. Ball averages imply $b\le v\le0$ everywhere. Weak continuity and the upper bound for the mass of compact sets imply $\mu_k[v]\ge f\,\mathrm dx$.

Let $B\Subset\Omega$ and $c>0$ with $f\le c$ on $B$ be fixed. For $w\in\mathcal W$, suppose $p$ is continuous on $\overline B$, $k$-convex in $B$, and satisfies
\[
 \mu_k[p]=c\,\mathrm dx\quad\text{in }B,\qquad p=w\quad\text{on }\partial B.
\]
Let $\widehat w=\max\{p,w\}$ in $B$ and $\widehat w=w$ elsewhere. This choice ensures $\widehat w\ge w$ even when $p$ and $w$ are unordered. Subharmonicity gives $p\le0$. On the sphere, every upper test for $\widehat w$ is an upper test for $w$. Thus $\widehat w$ is continuous and $k$-convex. Theorem 1.2 preserves the lower bound $f\,\mathrm dx$ inside $B$. For each compact $K\subset\Omega\setminus B$, the function $\max\{w,\widehat w-\delta\}$ agrees with $w$ near $K$ for each $\delta>0$. Letting $\delta\to0^+$ in the compact-set estimate preserves the lower bound on $K$, including on the sphere. Hence $\widehat w\in\mathcal W$.

The key estimate follows from the common trace. For $\delta>0$, the function $\max\{p,w-\delta\}$ agrees with $p$ outside a compact subset of $B$. By the mass identity (2.3) of Lemma 2.2 and weak lower semicontinuity on the open ball,
\[
 \mu_k[\widehat w]\big(B\big)
 \le\liminf_{\delta\to0^+}\mu_k[\max\{p,w-\delta\}]\big(B\big)
 =\mu_k[p]\big(B\big)=c|B|.
\]
Applying this construction to $w_j$, we obtain
\[
 0\le\|\widehat w_j-w_j\|_{L^1(\Omega)}
 \le\int_\Omega(-w_j)\,\mathrm dx-m\longrightarrow0.
\]
The modified sequence therefore has the same local limit $v$. It follows that $\mu_k[v]\big(B\big)\le c|B|$. For any $\eta>0$ and all sufficiently small balls centered at a given $x$, we can take $c=f(x)+\eta/2$ and have $c\le f+\eta$ throughout the ball. The Besicovitch covering theorem, applied locally, implies $\mu_k[v]\le(f+\eta)\,\mathrm dx$. Letting $\eta\to0^+$ proves the reverse inequality and hence equality of measures.

The use of replacements is adapted from Gehring [16, proof of Theorem 1.5(3)], as in Appendix C. See [the gluing argument](ExistPatch.lean), [the mass estimate](ExistGain.lean), [the covering argument](ExistBallBound.lean) and [the minimizing sequence](ExistOne.lean).

## 2. The normalized ball problem

By translation, dilation, homogeneity and uniform approximation of the boundary values, it suffices to solve
\[
 \mu_k[u]=\mathrm dx\quad\text{in }B_1,\qquad u=g\quad\text{on }\partial B_1
\]
for polynomial $g$. Indeed, the transformation back to $B_r(y)$ multiplies the solution by $r^2c^{1/k}$ and evaluates it at $(x-y)/r$. The boundary values are rescaled accordingly. Comparison for solutions with equal measures controls the uniform error by the error on the sphere. The result also follows if, for each $\varepsilon>0$, one constructs an exact solution of the equation with trace between $g$ and $g+\varepsilon$. Weak continuity identifies the measure of the uniform limit.

See [rescaling](ExistWeakUnit.lean), [continuous traces](ExistConstTrace.lean) and [the passage to exact boundary data](ExistNormalized.lean).

## 3. An obstacle with no contact in the ball

Let $\chi$ be a compactly supported $C^2$ cutoff equal to one on $\overline B_1$ and let $G=\chi g$. Choose $t,s>0$ sufficiently large that
\[
 b=G+t(|x|^2-1),\qquad v=-G+s(|x|^2-1)
\]
satisfy $D^2b\in\Gamma_k$, $F_k[b]>1$ and $\Delta v>0$ on $\mathbb R^n$. For $\varepsilon>0$ let
\[
 O=b+\frac{\chi^2}{\varepsilon}
 \bigl(\varepsilon+(t+s)(1-|x|^2)\bigr)^2.
\]
Then $O\ge b$, and $O$ is globally semiconcave since it is a quadratic plus a compactly supported $C^2$ function. On the sphere, $b=g$, $O=g+\varepsilon$ and $v=-g$. Inside $B_1$, writing $z=(t+s)(1-|x|^2)>0$, we have
\[
 O+v=\varepsilon+z+\frac{z^2}{\varepsilon}>\varepsilon.
\]

Let $u$ be the pointwise supremum of the continuous functions below $O$ which admit, at each point, a local $C^2$ lower support with admissible Hessian and $F_k\ge1$ at the point of contact. This class contains $b$ and is closed under finite maxima. If $O(x+h)+O(x-h)-2O(x)\le C\|h\|^2$ and $w_1,w_2$ are competitors, then
\[
 x\longmapsto\frac{w_1(x+h)+w_2(x-h)}2-\frac C2\|h\|^2
\]
is also a competitor. Indeed, the set of admissible matrices satisfying $\sigma_k\ge1$ is closed under arithmetic means. Taking the two suprema separately shows that $u$ has the same second difference bound as $O$. As a supremum of continuous functions, $u$ is lower semicontinuous. The second difference bound and lower semicontinuity at the reflected points imply upper semicontinuity.

An upper test for a competitor lies above its lower support. Ellipticity implies admissibility and $F_k\ge1$ for the test. For an upper contact of $u$ at $x$, add $\delta|y-x|^2/2$ to the test. On each sufficiently small closed ball centered at $x$, a competitor sufficiently close to $u$ at $x$ has an interior upper contact with the perturbed test up to a vertical shift. Letting the radius tend to zero and then $\delta\to0^+$ proves the same inequality for $u$.

At a point where $u<O$, an admissible lower test with $F_k>1$ could be decreased by a small positive multiple of the squared distance and then raised by a small constant. On a sufficiently small closed ball the modified test stays below $O$, remains admissible with $F_k\ge1$, lies strictly below $u$ on the sphere and exceeds $u$ at the center. A finite maximum of competitors dominates it on the sphere by compactness. Taking the maximum with the modified test inside the ball contradicts the definition of $u$. Hence admissible lower tests satisfy $F_k\le1$ wherever $u<O$.

Since $u$ is subharmonic, $u+v\le\varepsilon$ throughout $B_1$ by the maximum principle. The strict inequality for $O+v$ implies $u<O$ everywhere in $B_1$. We have both viscosity inequalities in the whole ball and $g\le u\le g+\varepsilon$ on its boundary.

See [the matrix inequality](ExistConeMean.lean), [the envelope](ExistObstacleBase.lean), [upper tests](ExistObstacleUpper.lean), [lower tests](ExistObstacleLower.lean) and [the explicit obstacle](ExistFreeBall.lean).

## 4. Identification of the Hessian measure

The main issue is that an almost-everywhere equation by itself does not exclude singular mass. Choose $A\ge0$ sufficiently large that $A|x|^2-u$ is convex. By the superadditivity property (2.1),
\[
 \mu_k[u]\le\mu_k[u]+\mu_k[A|x|^2-u]
 \le\mu_k[A|x|^2]=\binom nk(2A)^k\,\mathrm dx.
\]
In particular $\mu_k[u]\ll\mathrm dx$. This bound is used separately for each $\varepsilon$.

For completeness, the formal proof obtains a Lipschitz gradient from semiconcavity and subharmonicity. Let $\ell_x$ be an affine upper support of $u-A|\cdot|^2$ at $x$, with slope $g_x$. Write $p=g_y-g_x$, $m=\|p\|$ in the dual norm and $d=\ell_y(x)-\ell_x(x)$. Then $0\le d\le m\|x-y\|$. Lean uses the maximum norm for this step and the Euclidean quadratic $|x|^2$. Let $T=2n^2(n(A+1)+1)$. If $m>T^2\|x-y\|$, then $R=m/T$ satisfies $d<R^2$. Consider
\[
 \phi(z)=A|z|^2+\frac{\ell_x(z)+\ell_y(z)}2
        +|z-x|^2-\frac{T}{2m^2}\bigl(p(z-x)\bigr)^2 .
\]
On $\|z-x\|=R$, the last term in absolute value is at most $|p(z-x)|/2$. Using the smaller of the two supports, we obtain $u(z)-\phi(z)\le d/2-R^2<-d/2=u(x)-\phi(x)$. Thus $u-\phi$ attains an interior maximum. But $\Delta\phi=2n(A+1)-T\sum_i p(e_i)^2/m^2<0$ since $m^2\le n^2\sum_i p(e_i)^2$. This contradicts subharmonicity. The slopes are therefore Lipschitz. The support inequalities at $x$ and $x+h$ identify $g_x$ with $D(u-A|\cdot|^2)(x)$.

By Rademacher's theorem, $Du$ is differentiable almost everywhere. At such a point $x$ the second-order Taylor polynomial $P$ satisfies $u(y)-P(y)=o(|y-x|^2)$. The tests $P+\delta|y-x|^2$ yield admissibility and $F_k[P]\ge1$ as $\delta\to0^+$. In particular $D^2P$ is in the open cone, so the tests $P-\delta|y-x|^2$ are admissible for small $\delta>0$ and imply $F_k[P]\le1$.

Let $0<t<1$ be fixed. Choose $a>0$ sufficiently small that the two quadratics
\[
 P_\pm(y)=P(y)\pm a\left(|y-x|^2-\frac{1+t^2}{2}r^2\right)
\]
are admissible with densities in $[t,1/t]$. For all sufficiently small $r>0$, $P_+<u<P_-$ on $B_{tr}(x)$, with the inequalities reversed strictly on $\partial B_r(x)$. The mass identity applied to $\max\{u,P_+\}$ and $\max\{u,P_-\}$, using locality on the inner ball, gives
\[
 t\,\mu_k[u]\big(B_{tr}(x)\big)\le |B_r(x)|,\qquad
 t\,|B_{tr}(x)|\le\mu_k[u]\big(B_r(x)\big).
\]
Using the first inequality at radius $r/t$ and the second at radius $r$ yields
\[
 t^{n+1}|B_r(x)|\le\mu_k[u]\big(B_r(x)\big)
 \le t^{-(n+1)}|B_r(x)|.
\]
The good centers have full measure for both measures by absolute continuity. The Besicovitch covering argument and $t\to1^-$ give $\mu_k[u]=\mathrm dx$ in $B_1$.

See [the gradient estimate](ExistPeanoGrad.lean), [Rademacher's theorem](ExistPeano.lean), [the Taylor tests](ExistJets.lean), [absolute continuity](ExistTaylorBound.lean), [the two radii](ExistTaylorDensity.lean) and [the measure identity](ExistTaylor.lean).

## 5. General data

The preceding steps prove Lemma C.2 on $\Omega$. Approximate $\mu$ locally weakly by $f_i\,\mathrm dx$ with $0\le f_i\in C_c^\infty(\Omega)$ and $\int_\Omega f_i\,\mathrm dx\le\mu(\Omega)$. Each bounded solution with zero boundary values belongs to $\mathcal F_k(\Omega)$ by the constant approximating sequence. The uniform mass bound permits application of Theorem 1.4(i). This proves part (ii).

See [the measure approximation](ExistDensity.lean), [the final passage to the limit](ExistArbitrary.lean) and [the assembled proof](ExistDirect.lean).
