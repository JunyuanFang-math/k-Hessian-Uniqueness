# Stability in Theorem 1.4(i)

[Verification plan](PLAN.md) · [Lean theorem](Stability.lean#L92) · [Current audit](reference-update.log)

## Statement and scope

[Verified.Paper.stability_1_4](Stability.lean#L92) holds for $1\le k\le n$. Let $\Omega$ be a bounded $k$-hyperconvex domain, let $u_i\in\mathcal F_k(\Omega)$ have uniformly bounded Hessian masses, and let $\mu$ be a finite nonnegative measure. As in (1.5), assume that $\int_\Omega\psi\,\mathrm d\mu_k[u_i]\to\int_\Omega\psi\,\mathrm d\mu$ for every real $\psi\in C_c(\Omega)$. Lean proves that there exists a unique $u\in\mathcal F_k(\Omega)$ with $\mu_k[u]=\mu$ and that $u_i\to u$ in $L^1(\Omega)$.

This proves existence for data obtained as such limits. The [proof of part (ii)](EXISTENCE.md) constructs such a sequence on the original domain. For all orders, the [direct construction](NONLINEAR.md) uses solutions with constant density on balls and proves their existence. The earlier result [Verified.stability](Hessian/Verified.lean#L103) remains available with its extra hypotheses. The new theorem discharges the compactness estimates and uses no enclosing-ball majorants.

## Reading order

1. **Uniform integrability for $k>1$.** [StabilityTail](StabilityTail.lean) uses (5.6) of [Proposition 5.3](SectionFive.lean#L56) with $u=0$, $v=u_i$. The [quadratic test](Hessian/Quadratic.lean) has density $c>0$. Writing $M_0=\sup_i\mu_k[u_i]\big(\Omega\big)$, we obtain $ct^k|\{u_i<-t\}|\le M_0$. The dyadic sum yields

   $$
   \int_E |u_i|\,\mathrm dx\le a|E|+\frac{4M_0}{ca^{k-1}},\qquad a>0.
   $$

   Taking $a=1$ bounds the global norms. Choosing $a$ large and then $|E|$ small proves uniform integrability. In the code, the distribution estimate absorbs $1/c$ into the constant.
2. **Local compactness.** [StabilityCompact](StabilityCompact.lean) selects a locally Cauchy subsequence on any open set. [StabilityLimit](StabilityLimit.lean) constructs a common representative of the local limits. [StabilityClosure](StabilityClosure.lean) identifies its $k$-convex representative. The two results in [StabilityInterior](StabilityInterior.lean) cover smooth functions eventually admissible on each compact set and then arbitrary $k$-convex functions with uniform local $L^1$ bounds. No boundary regularity enters this step.
3. **The boundary and the limit.** For fixed $m$, the map $w\mapsto\max\{w,m\zeta\}$ preserves local $L^1$ convergence, where $\zeta$ is as in (5.1). By (5.2) of Lemma 5.1 and weak continuity, the approximants of the limit have uniformly bounded masses. By (5.3) of Remark 5.2 the limit belongs to the boundary class, and (5.4) recovers its total mass. [Boundary closure](Hessian/Existence.lean) shows that the limit satisfies (1.4). [Continuous tests](Hessian/EstContinuous.lean) identify its measure. [Stability](Stability.lean) applies uniqueness and the uniform estimates on complements of compact sets. The formal proof establishes global convergence along further subsequences before concluding for the full sequence.
4. **The linear case.** [Lemma C.1 in the companion](../alternative-proofs-and-lean/alternative-proofs.pdf) gives the direct argument. [StabilityLinearField](StabilityLinearField.lean) takes $a_j=\max\{v,j\zeta\}$ and $b_j=\max\{a_j,-1/j\}$. [StabilityLinearPair](StabilityLinearPair.lean) approximates $b_j-a_j$ by smooth nonnegative functions $g$ supported in $\Omega$ with bounded $\|\Delta g\|_1$. [Integration by parts](StabilityLinearSmooth.lean) controls $\|g\|_1$. The [radial estimate](StabilityRadial.lean) and [coordinate change](StabilityLinearPoint.lean) bound $\int_Eg$ by $\varepsilon+C_\varepsilon |E|$. [StabilityLinear](StabilityLinear.lean) extends the estimate for $|v|$ from compact to measurable sets.

[Estimate (5.7)](ExistDiameter.lean#L15), called `Verified.estimate_5_4` in Lean, uses the Euclidean diameter $d$ of $\Omega$. For $k>1$ the proof of Lemma C.1 uses $\phi(x)=|x-x_0|^2/d^2-1$ and chooses $a=d^{2-n/k}M^{1/k}$ when $M>0$. For $k=1$ the proof in Appendix C and [the formal proof](ExistBoundOne.lean) apply the bound to $\lambda a_j,\lambda b_j$ and divide by $\lambda$. The additive error $d^2/\lambda$ vanishes as $\lambda\to\infty$.

## Reproduction

Run `./verify-stability` in this directory to rebuild SectionFive and all fourteen stability modules using the existing compiled core. The script checks the earlier sources against their recorded hashes and runs [AuditSectionFive](AuditSectionFive.lean), [AuditStability](AuditStability.lean) and separate kernel replays. The [earlier log](stability.log) records the exact statements, including the hypotheses. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A proof in Lean certifies the encoded statement. The correspondence with each written proof must be reviewed separately.
