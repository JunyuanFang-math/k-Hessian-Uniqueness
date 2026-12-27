# Theorem 1.4 on a fixed domain

[Theorem statements](ExistenceResults.lean#L52) · [Proof of part (ii)](ExistDirect.lean#L32) · [Audit](AuditExistence.lean) · [Current audit](reference-update.log)

## What Lean proves

| Assertion | Scope |
|---|---|
| Theorem 1.4(i) | [Verified.Paper.stability_1_4](Stability.lean#L92) constructs a unique solution for the limit of the given sequence of Hessian measures and proves convergence in $L^1(\Omega)$ for $1\le k\le n$. The uniform mass bound and the local weak convergence are the two hypotheses in (1.5). |
| Estimate (5.7) | [Verified.estimate_5_4](ExistDiameter.lean#L15) holds for every member of the boundary class. The proof allows $C=2^n+4$. |
| [Lemma C.2 in the companion](../alternative-proofs-and-lean/alternative-proofs.pdf) | [Verified.smooth_dirichlet](ExistDirect.lean#L27) supplies a bounded solution with zero trace on $\Omega$ for $0\le f\in C_c^\infty(\Omega)$ and every $1\le k\le n$. |
| Theorem 1.4(ii) | [Verified.Paper.theorem_1_4_ii](ExistDirect.lean#L32) proves existence and uniqueness for every finite nonnegative measure and all $1\le k\le n$. |
| Both parts | [Verified.Paper.theorem_1_4](ExistenceResults.lean#L52) proves stability for the same unique solution. |

## The direct proof

The [proof guide](NONLINEAR.md) explains why a constant right-hand side on balls suffices. An obstacle on $\mathbb R^n$ allows us to construct solutions with density one and uniformly approximate the prescribed trace. Semiconcavity excludes any singular Hessian mass. The proof uses local comparisons of Hessian measures to identify the density. [The normalized problem](ExistWeakUnitDef.lean) is proved in [one_unit](ExistDirect.lean).

For smooth $f\ge0$, the upper bound on the mass of a ball follows by taking the maximum of a competitor and a solution with density $c\ge\sup_B f$ and the same trace. Appendix C explains how this changes the local step in the proof of Lemma C.2. [Theorem 1.4(i)](Stability.lean#L92) and [measure approximation](ExistDensity.lean) then yield part (ii).

## A second route using classical solvability

Let $a,g$ be real polynomials on $\mathbb R^n$ and suppose $a>0$ throughout $\overline B_1$. The earlier proof via [PolynomialUnit](ExistPolyUnit.lean) assumes the existence of $p\in C^2(B_1)\cap C(\overline B_1)$ with
\[
 D^2p\in\overline\Gamma_k,\qquad F_k[p]=a\quad\text{in }B_1,\qquad p=g\quad\text{on }\partial B_1.
\]
The unknown $p$ need not be polynomial. This is a special case of [Trudinger and Wang, Hessian measures II, Theorem 3.2, p. 587](https://maths-people.anu.edu.au/~wang/publications/1-Hessian-Measure2.pdf#page=9) [46], where the Dirichlet theorem is attributed to Caffarelli, Nirenberg and Spruck. The polynomial argument in Subsection C.2 invokes this result for $k\ge2$. In Lean it occurs as a hypothesis of the separate implication [existence_of_polynomial_unit](ExistenceResults.lean). The earlier [constant-density Perron construction](Hessian/UnitPerron.lean) does not establish this variable-density statement.

[ClassicalBallData](ExistUnit.lean) expresses the boundary values by convergence of $p-g$ to zero outside compact subsets of the open ball. On a bounded ball with continuous $g$ this is equivalent to continuous extension with boundary value $g$. Balls are Euclidean, transported to the coordinate model by [coord](Hessian/TW2Bridge.lean). For $B=B_r(y)$ the normalized function is $z\mapsto p(y+rz)/r^2$. Both data remain polynomial under this change and the Hessian is unchanged at corresponding points.

### The argument in Appendix C

1. [The barrier](ExistBarrier.lean) is the maximum of a strictly convex negative quadratic and a multiple of the given exhaustion. It equals the quadratic near $\operatorname{supp} f$. Its total Hessian mass need not be bounded.
2. [The minimizing sequence](ExistMin.lean) consists of continuous subsolutions $b\le w_j\le0$. After extracting a subsequence, we have $w_j\to v$ locally in $L^1$. The inequalities $b\le v\le0$ follow everywhere by ball averages. They supply the boundary values.
3. [Polynomial approximation](ExistPolynomial.lean) treats the trace and density on a fixed interior ball. The [comparison estimate](ExistUniform.lean) uses a negative quadratic $Q$ and proves $\|p_i-p_j\|_\infty\le2(\varepsilon_i+\varepsilon_j)$. The [closure argument](ExistLocalClosure.lean) and weak continuity identify the local solution.
4. [Replacement](ExistPatch.lean) raises $w_j$ on the ball and keeps it fixed elsewhere. At a boundary point a test touching the replacement from above also touches $w_j$ from above. For compact $K$ outside the open ball, $\max(w_j,\widehat w_j-\delta)$ equals $w_j$ near $K$. The compact-set upper bound for weak convergence preserves the lower bound on the measure there.
5. The decisive estimate is
   \[
   0\le\|\widehat w_j-w_j\|_{L^1(\Omega)}
       \le\int_\Omega(-w_j)\,\mathrm dx-m\longrightarrow0.
   \]
   Thus every fixed interior ball gives the same limit $v$. [Identification on open sets](ExistModel.lean) and [the smooth data lemma](ExistSmooth.lean) yield $\mu_k[v]=f\,\mathrm dx$ in $\Omega$. The use of local replacements adapts [Gehring, proof of Theorem 1.5(3)](https://arxiv.org/pdf/2607.21755#page=10) [16]. The minimizing sequence avoids assuming continuity of the envelope.
6. [Measure approximation](ExistDensity.lean) restricts $\mu$ to compact sets increasing to $\Omega$ and mollifies inside the domain. It gives local weak convergence and masses at most $\mu(\Omega)$. [The final step](ExistArbitrary.lean) places each bounded solution in $\mathcal F_k(\Omega)$ by a constant sequence and invokes part (i).

For $k=1$ the classical polynomial ball theorem follows from [finite-dimensional polynomial inversion](ExistPoissonSolve.lean). On polynomials of degree at most $\ell$, $P\mapsto\Delta((|x-y|^2-r^2)P)$ is injective by the maximum principle and therefore surjective. [The polynomial spaces](ExistPoissonPoly.lean) also supply uniform approximation by Stone–Weierstrass.

## Reproduction

Run `./verify-existence` in this directory. It verifies the source hashes against the more recent of the [reference update](reference-update.log) and the [stability run](stability.log), uses the corresponding local compiled modules, rebuilds the 49 existence modules, runs the Section 5, stability and existence audits and replays each new module separately. The [earlier log](existence.log) includes the definitions, theorem signatures and allowed axioms. The audit checks the direct proof for all orders, the independent linear proof and the two reductions to classical solvability separately. It checks that the direct proof uses the obstacle construction and the measure identity and excludes the classical ball hypotheses, exhaustion data and enclosing-ball majorants.

The checker verifies the formal statements. The match with the written argument remains a matter of mathematical review. For the linear case of (5.7), Appendix C and the formal proof scale the two truncations by $\lambda$ and divide the estimate by $\lambda$. [The formal proof](ExistBoundOne.lean) chooses $\lambda=d^2/\varepsilon$ to make the additive error at most $\varepsilon$.
