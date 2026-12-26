# Local Hessian measures and the estimates in Section 2

For $1\le k\le n$ and $\Omega\subset\mathbb R^n$ open, [Hessian.TW2.target](Hessian/EstLocal.lean#L11) proves the original [measure theorem](Hessian/TW2Goals.lean). The measure $\mu_k[u]$ is uniquely determined by each admissible $u$. The converse question, whether the data and boundary condition determine $u$, still requires the arguments at common poles. See the [verification plan](PLAN.md).

## Statements to inspect first

| Question | Checked declaration | Scope |
|---|---|---|
| Does the definition agree with Subsection 1.1? | [paperPhi_iff](Hessian/EstPhi.lean) | The $C^2$ upper tests and properness on each component are equivalent to the quadratic tests and local properness in `Phi`. |
| Can we define $\mu_k[u]$ for every $u\in\Phi^k(\Omega)$? | [PaperPhi.graph](Hessian/EstPaper.lean#L15) | The Radon measure is the limit for every locally admissible smooth approximation. |
| What is the weak topology? | [PaperPhi.weak](Hessian/EstPaper.lean#L18) | Convergence against each real $\varphi\in C_c(\Omega)$ for local $L^1$ convergence to an admissible limit. |
| Which part of [47] is used? | [Verified.moving_integrals](Hessian/EstContinuous.lean#L58) | The diagonal Hessian and a nonnegative varying weight, as used in Lemma 2.1. |
| Where are (2.1)–(2.4)? | [PaperPhi.addition, branch, off_poles, balance and weighted](Hessian/EstPaper.lean) | These statements use the constructed operator and the manuscript's admissibility conditions. |
| Where are (2.5)–(2.6)? | [TW2.local_estimates](Hessian/EstUniformBall.lean#L76) | One constant $C(n,k)$ works on every ball for every indicated order. |
| What is proved for uniqueness? | [Verified.unique_all](Hessian/MaximumAll.lean#L60) | On a bounded $k$-hyperconvex domain, two members of $\mathcal F_k(\Omega)$ with equal Hessian measures agree everywhere (Theorem 1.4(ii)). See the [direct proof of Lemma 4.3](LIOUVILLE-STRATEGY.md). |

## 1. Mass and weighted gradients

Let $V\Subset U$ be open and let $h\le0$ be $C^2$ and $k$-convex on $U$. For the estimates on general open sets, assume $\int_U |h|\,\mathrm dx<\infty$. [TW2.mass_bound](Hessian/EstWeighted.lean#L80) proves the local mass estimate for $1\le k\le n$. The special case $k=2$ is `TW2.mass_two`. For $2\le k\le n$, [TW2.gradient_bound](Hessian/EstWeighted.lean#L73) proves
\[
\int_V |Dh|^q F_j[h]\,\mathrm dx
 \le C\left(\int_U |h|\,\mathrm dx\right)^{j+q},
 \qquad 0\le j<k,\quad q\ge0,\quad q(n-k)<n(k-j).
\]
The constant depends on $n,k,j,q,U,V$. At $k=n$ the displayed condition permits every finite $q\ge0$.

The proof first controls the gradient in $L^1$ by a [divergence calculation](Hessian/EstSeed.lean). It then uses a [localized Sobolev estimate](Hessian/EstBoostLimit.lean), the [directional Newton inequality](Hessian/EstNewton.lean) and [weak divergence of the Newton tensor](Hessian/EstWeakDiv.lean). The last step for the mass estimate uses the gradient exponent zero in the divergence calculation and the weighted exponent one at order $k-1$. This route avoids assuming a Dirichlet replacement theorem.

On a ball, [TW2.input_ball](Hessian/EstIntegrable.lean#L183) proves the integrability of $h$ up to the outer radius. [Scaling](Hessian/EstBalls.lean) gives (2.5) and (2.6), and [taking a finite maximum](Hessian/EstUniformBall.lean) removes any dependence of the constant on $j$. The [Section 3 formulation](Hessian/EstClassical.lean) includes monotonicity of the means and uses $2k\le n$ for the powers of $R$ written with natural-number exponents.

## 2. The energy estimate and the smooth limit

The [energy estimate](Hessian/EstEnergy.lean) for $2\le k\le n$ is
\[
 \int_V |h|^m F_j[h]\,\mathrm dx
 \le C\left(\int_U|h|\,\mathrm dx\right)^k,
 \qquad j+m=k,\quad m\in\{1,\ldots,k\}.
\]
In particular, this includes $j=k-1$, $m=1$. The formalization covers this integer range of [46, Theorem 4.3].

The essential step for the smooth limit is to control differences against a Hessian density. Let $u,v$ be two nonpositive smooth approximants, and write $s=u+v$, $d=u-v$. For $0\le j\le k-2$, [TW2.gap_step](Hessian/EstPass.lean#L14) gives an intermediate open set $V\Subset W\Subset U$ such that, for $q>2$ and $\eta>0$,
\[
\begin{aligned}
\int_V |d|F_{j+1}[s]\,\mathrm dx
&\le 2\eta\int_W\left(F_{j+1}[s]
  +\big(1+(|Ds|+|Dd|)^q+d^2\big)F_j[s]\right)\mathrm dx\\
&\quad+2C_\eta\int_W|d|F_j[s]\,\mathrm dx .
\end{aligned}
\]
For fixed $q$, the constant is independent of $u,v$. The [test field](Hessian/EstVector.lean) combines $\sqrt{d^2+b^2}\,Ds$ and $ab\arctan(d/b)\,Dd$. A [positive quadratic term](Hessian/EstAbsorb.lean) controls the mixed product. The estimate remains valid where $F_j[s]=0$.

The [uniform bound](Hessian/EstBudget.lean) supplies a $q>2$ for which the first integral on the right is bounded when the $L^1$ norms are bounded. At order zero the last integral is the $L^1$ difference. Induction and then $\eta\to0^+$ prove [convergence at order $k-1$](Hessian/EstInduct.lean). A [common translation](Hessian/EstShift.lean) removes the sign condition on an interior set. By [integration by parts twice](Hessian/EstCompare.lean), the test integrals of $F_k[u]$ and $F_k[v]$ are then close. The case $k=1$ follows by [Green's identity](Hessian/EstOne.lean).

The same argument for continuous tests is used in both local formulations.

- [Hessian.TW2.smooth_limit](Hessian/EstMeasure.lean#L22) applies to every admissible approximation of a viscosity field. The [Radon limit](Hessian/EstRadon.lean), [interleaving argument](Hessian/TW2Interleave.lean) and [diagonal argument](Hessian/TW2Diagonal.lean) establish existence, independence of the approximating sequence and continuity.
- [TW2.patch_smooth_limit](Hessian/EstPatch.lean#L99) proves the limit for an approaching sequence of patches in the imported formalization. Its potential class uses submean inequalities. This result does not assert density for every potential in that class or the stronger implication from convergence in measure to local $L^1$ convergence.

## 3. Varying weights and Lemma 2.1

Let $a_i,b_i$ be decreasing sequences of finite continuous admissible functions with admissible pointwise limits $f,g$, respectively. Assume that $f\ge0$ and that $f$ is bounded on compact subsets. For each real $\varphi\in C_c(\Omega)$, [Verified.moving_integrals](Hessian/EstContinuous.lean#L58) proves
\[
 \lim_{i\to\infty}\int_\Omega \varphi a_i\,\mathrm d\mu_k[b_i]
 =\int_\Omega \varphi f\,\mathrm d\mu_k[g].
\]
Here $g$ may have poles. This is the diagonal case of [47, Theorem 2.6] used in the proof. The general mixed-Hessian theorem would allow distinct functions in the Hessian slots.

For the [compact-set upper bound](Hessian/EstTW3Upper.lean) one first replaces the weight by an earlier term. The difficulty is the lower bound on an open set when $f$ is discontinuous. Let $\chi$ be a smooth cutoff supported in this set and equal to one on a given compact subset. Use the corrected weight
\[
 \chi^2(a_i+\delta a_i^2),\qquad \delta>0.
\]
For a smooth weight the second derivative of the correction contains the positive term $2\delta\chi^2 Da_i\otimes Da_i$. This term controls the product containing $D\chi$ and $Da_i$ by [positivity of the Newton tensor](Hessian/EstConvex.lean). The [one-sided comparison](Hessian/EstCompareWeight.lean) bounds the remaining error by a constant times the order $k-1$ difference above. The constant may depend on $\delta$. The [ordered approximation](Hessian/EstOrdered.lean) preserves the order of the two functions being compared and controls finitely many test integrals at each stage. One first passes to the limit for fixed $\delta$ and then lets $\delta\to0^+$. See [weighted_order](Hessian/EstOrder.lean) and the [open-set bound](Hessian/EstTW3Reduce.lean).

The [strict-branch argument](Hessian/Locality.lean) applies this result separately to the two exponential weights. The resulting estimate holds on the complement of the common pole set. Controlling the measure on the common pole set is the additional difficulty in Theorem 1.2.

## 4. Order zero in Lemma 3.1

In (3.9), $T_j(D^2W_m)$ denotes evaluation at the Hessian. Since $\sigma_1(A)=\operatorname{tr} A$, its derivative in the direction $H$ is $I:H$. Thus $T_0(A)=I$ for every symmetric $A$. By (3.8) and (3.9),
\[
 \rho_{0,m}
 =\frac{p_m\cdot T_0(D^2W_m)p_m}{|W_m|}
 =\frac{|p_m|^2}{|W_m|}
 =|W_m|\,|D\vartheta_m|^2 .
\]
The [combined identity](Hessian/EstIdentities.lean) uses [Step.Data.zero_energy](Hessian/Step.lean#L171) and [quotientEnergy_eq](Hessian/Rigidity.lean). It applies whenever $j=0$, including the last step of the descent for $k>1$.

## Order of total masses

The following specialization of [Boundary.order](Hessian/Boundary.lean#L39) to the [proved local laws](Hessian/EstLocal.lean) uses the quadratic test convention. [Verified.lemma_5_1](SectionFive.lean#L14) proves (5.2) with the manuscript’s smooth test convention. [Verified.proposition_5_2](SectionFive.lean#L56) uses this result and the capacity in (5.5) to prove (5.6) of Proposition 5.3.

```lean
import Hessian.EstLocal
open MeasureTheory Set Hessian

example {n k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hΩ : Hyperconvex k Ω) {u v : FieldOn Ω}
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : Phi k v)
    (h : u ≤ v) (hn : v ≤ 0) :
    BoundaryClass k (hessianMeasure k) v ∧
      hessianMeasure k v univ ≤ hessianMeasure k u univ := by
  obtain ⟨L,W⟩ := Verified.local_laws hk hkn hΩ.1
  exact Boundary.order (L.calculus hΩ.1) hΩ hk W hu hv h hn
```

The [full audit](Audit.lean) checks the local laws and the order of total masses. The [Section 5 audit](AuditSectionFive.lean) checks Lemma 5.1 and Proposition 5.3. The example above is included here for readability. [PLAN.md](PLAN.md) records the remaining hypotheses in the rest of the manuscript.
