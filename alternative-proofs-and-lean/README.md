# Alternative proofs for the Lean formalization

**Junyuan Fang and Nguyen Cong Phuc**

[Companion PDF](alternative-proofs.pdf) · [LaTeX source](alternative-proofs.tex) · [Lean proof guide](../lean/README.md)

This note accompanies our paper [*Uniqueness for the k-Hessian equation with measure data*](../manuscript/hessian-uniqueness.pdf) ([LaTeX source](../manuscript/hessian-uniqueness.tex)). The paper proves Lemma 4.3 in Section 4 and Theorem 1.4 in Subsection 5.1. We retain the letters B and C here so that references in the Lean guides remain valid. Numbers outside these appendices refer to the paper.

| Companion | Result in the paper | Lean proof |
|---|---|---|
| Appendix B, pp. 1–4 | Lemma 4.3, Liouville theorem | [Direct proof](../lean/Hessian/PaperLiouville.lean#L60) and [proof of the estimates](../lean/LIOUVILLE-STRATEGY.md) |
| Subsection C.1, pp. 4–6 | Theorem 1.4(i), stability | [Stability](../lean/Stability.lean#L92) and [uniform integrability](../lean/STABILITY.md) |
| Subsection C.2, pp. 6–8 | Lemma C.2, the smooth data step in Theorem 1.4(ii) | [Dirichlet problem](../lean/ExistDirect.lean#L27) and [constant density on balls](../lean/NONLINEAR.md) |
| Subsection C.3, p. 8 | Theorem 1.4(ii), existence and uniqueness | [Approximation of the data](../lean/ExistDensity.lean#L173) and [existence and uniqueness](../lean/ExistDirect.lean#L32) |

The first proof of Lemma C.2 uses classical solvability for polynomial data when $k\ge 2$. The paragraph “The ball replacement in Lean” explains how the formal proof obtains the required mass bound using a positive constant density on each ball. The [existence guide](../lean/EXISTENCE.md) gives the precise hypotheses of both arguments.

The Lean names retain earlier numbering. Lemma 4.3 appears as `lemma_4_2` and [Theorem 1.4](../lean/ExistenceResults.lean#L52) as `theorem_1_3`. See the [verification plan](../lean/PLAN.md), [checked statements](../lean/Statements.txt) and [audit summary](../lean/Verification.txt).

To build the note, run `pdflatex alternative-proofs.tex` in this folder until the references stabilize.
