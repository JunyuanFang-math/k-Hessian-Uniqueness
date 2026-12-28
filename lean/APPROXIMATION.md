# Admissible approximation for the real $k$-Hessian equation

Let $1\le k\le n$, let $\Omega\subset\mathbb R^n$ be open, and let $u\in\Phi^k(\Omega)$ in the sense of [Phi](Hessian/Model.lean). Thus $u$ is upper semicontinuous, takes no value $+\infty$, and is finite at some point of every nonempty open subset of $\Omega$. At each finite contact from above by a quadratic polynomial, the Hessian of that polynomial belongs to the closed cone $\overline{\Gamma}_k$.

## What Lean proves

1. [Hessian.TW2.approximation](Hessian/ApproxCone.lean#L81) proves the [original project goal](Hessian/TW2Goals.lean). The function $u$ is finite almost everywhere and belongs to $L^1_{\mathrm{loc}}(\Omega)$. There exists one sequence converging to $u$ in $L^1_{\mathrm{loc}}(\Omega)$ which, on each compact subset of $\Omega$, is eventually $C^2$ and $k$-admissible.
2. [Hessian.TW2.admissible_approximation](Hessian/ApproxAdmissible.lean#L19) proves the local decreasing approximation used in the proof of Lemma 2.1 of our manuscript. For every open $D\Subset\Omega$, there exist $v_j\in C^\infty(\mathbb R^n)$ such that
   $$
   D^2v_j(x)\in\overline{\Gamma}_k,\qquad
   v_{j+1}(x)\le v_j(x),\qquad
   \lim_{j\to\infty}v_j(x)=u(x)\qquad (x\in D).
   $$
   The restrictions of the $v_j$ to $D$ also satisfy the quadratic-test definition. Convergence holds at every pole. The sequence may depend on $D$.
3. [Hessian.Approx.representatives](Hessian/ApproxOrder.lean#L44) proves that $u\le v$ almost everywhere implies $u\le v$ everywhere for two such representatives. This result uses only $k\ge1$ and openness of $\Omega$.
4. [Hessian.Reg.whole_approximation](Hessian/RegRadial.lean#L73) proves the statement before (3.5) on $\mathbb R^n$ for strictly negative functions. The same kernel works for both $U$ and $V$. The [proof of Lemma 3.1](LEMMA-3-1.md) explains how convergence at every pole also follows from almost everywhere convergence and the submean inequality.

These results start from the viscosity definition. The imported [Lemma 2.4 of Trudinger and Wang, Hessian measures II](Hessian/TW2Approximation.lean) [35] uses a separate definition in terms of submean inequalities for truncations. Its full equivalence and the monotonicity of an arbitrary family of standard radial mollifications are separate assertions. The construction here does not require either as a hypothesis.

## Why the heat estimate is useful

The difficulty is to justify averaging before local integrability has been proved. Let $P\subset\Omega$ be compact, $U$ open with $\overline U\subset\operatorname{int} P$, and $C$ an upper bound for $u$ on $P$. We denote by $g$ the function $C-u$ on $U$, extended by zero outside $U$. Initially $g$ can take the value $+\infty$.

Let $B$ be a positive definite matrix such that $\operatorname{tr}(BA)\ge0$ for every symmetric $A\in\overline{\Gamma}_k$. For $s>0$ we write

$$
p_s(z)=s^{-n}\exp\left(-\frac{\langle B^{-1}z,z\rangle}{s^2}\right),
\qquad m=\int_{\mathbb R^n}p_1(z)\,dz,
\qquad H_s f=p_s*f.
$$

The kernel has mass $m>0$. With the convention $H_0f=mf$, [the heat equation](Hessian/ApproxHeat.lean) takes the form

$$
\partial_s H_s f=\frac{s}{2}\operatorname{tr}(B D^2 H_s f).
$$

**The uniform estimate.** For every continuous $f$ with $0\le f\le g$, every finite point $x\in P$, and all sufficiently small $s>0$,

$$
H_s f(x)\le m(C-u(x))+s^3\int_{\mathbb R^n}f(y)\,dy. \tag{1}
$$

The range of $s$ is independent of $f$ and $x$. Indeed, $p_t(x-y)\le s^3$ when $0<t\le s$, $x\in\partial P$, and $y\in U$, by [Gaussian decay](Hessian/ApproxDecay.lean). At $t=0$ the bound follows from $f\le g$. A [second-order Taylor estimate](Hessian/ApproxTest.lean) first extends the quadratic contact condition to smooth tests. We apply [comparison](Hessian/ApproxComparison.lean) to $u+H_t f/m-\varepsilon t$ on $[0,s]\times P$. If the desired bound fails, then for sufficiently small $\varepsilon>0$ the maximum occurs at a time $t>0$ and at an interior point of $P$. The smooth spatial upper test has Hessian $-D^2 H_t f/m$, so $\partial_t H_t f\le0$. The derivative from the left at the maximum instead forces $\partial_t H_t f\ge m\varepsilon$. This proves [(1)](Hessian/ApproxBound.lean).

**Local integrability.** We take $B=I$, fix a sufficiently small $s\le1/2$, and shrink $U$ so that $p_s(z-y)\ge1/2$ for all $z,y\in U$. By properness there is a finite point $z\in U$, even when the center of the neighborhood is a pole. It follows from (1) that

$$
\left(\frac12-s^3\right)\int_{\mathbb R^n}f(y)\,dy
\le m(C-u(z)).
$$

The left coefficient is positive. Taking increasing continuous minorants of $g$ proves [local integrability and almost everywhere finiteness](Hessian/ApproxLocal.lean). We can now [pass to $g$ in (1)](Hessian/ApproxAverage.lean).

**The cone condition.** Let $\psi$ be a smooth nonnegative compactly supported kernel with $x-\operatorname{supp}\psi\subset U$, and write $h=\psi*g$. Averaging (1) in the spatial variable yields

$$
H_s h(x)\le m h(x)+s^3
\left(\int_{\mathbb R^n}g(y)\,dy\right)
\left(\int_{\mathbb R^n}\psi(y)\,dy\right).
$$

If $\operatorname{tr}(B D^2h(x))>0$, the heat equation and continuity of the second derivatives at scale zero force a positive increase of order $s^2$. This contradicts the [order $s^3$ error](Hessian/ApproxTrace.lean). Hence $\operatorname{tr}(B D^2 h(x))\le0$. By [separation of the closed cone](Hessian/ApproxSeparation.lean), $-D^2 h(x)\in\overline{\Gamma}_k$. Applying this to normalized mollifiers on an exhaustion proves the [local $L^1$ assertion](Hessian/ApproxPatch.lean).

**Recovery of pointwise order.** Suppose $u\le v$ almost everywhere and $u(x)$ is finite. Every continuous nonnegative minorant of $(C-v)^+$ on $U$, extended continuously by zero, lies below $g$ almost everywhere. Its heat average therefore satisfies (1). Letting $s\to0^+$ and then increasing the minorants gives $(C-v(x))^+\le C-u(x)$ for $x\in U$. In particular $v(x)$ cannot equal $-\infty$. The inequality at poles of $u$ is immediate.

**Decreasing approximation.** On a fixed compact set we localize the kernel $p_s/m$ for $B=I$ by a smooth cutoff. At each cutoff radius we choose $s$ so small that the lost mass and the error in (1) are both small. A positive constant tending to zero places $C-\psi*g$ [strictly above $u$](Hessian/ApproxLower.lean). Upper semicontinuity gives the [corresponding local upper estimate](Hessian/ApproxUpper.lean). By compactness, every approximant eventually dominates all later approximants on the whole compact set. We may therefore choose [one decreasing subsequence](Hessian/ApproxSelect.lean). This proves [pointwise convergence on the compact set](Hessian/ApproxDecreasing.lean), including convergence to $-\infty$. Applying it on $\overline D$ and using the [smooth viscosity criterion](Hessian/ApproxSmoothPhi.lean) yields the stated result.

## Passage to the measure

[Hessian.TW2.smooth_limit](Hessian/EstMeasure.lean#L22) proves existence of a local weak Radon limit along every admissible approximation. The [interleaving argument](Hessian/TW2Interleave.lean) identifies the limits, and the [diagonal argument](Hessian/TW2Diagonal.lean) proves weak continuity. [PaperPhi.weak](Hessian/EstPaper.lean#L18) states the result using $C^2$ upper tests and compactly supported continuous test functions.

The [estimates and weighted convergence argument](ESTIMATES.md) now supply the graphs and the diagonal weighted limit needed in Lemma 2.1. The heat comparison argument is local. The boundary condition and uniform total-mass bound in (1.4) impose further restrictions. See the [verification plan](PLAN.md) for the current scope of the uniqueness theorem.
