import Hessian.Sigma
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Matrix.Spectrum

/-! Real roots of the elementary symmetric polynomial along the identity.
The convention for the Hessian operator fixes the normalization as a Hasse
derivative of the characteristic polynomial of the negative matrix. -/
open Polynomial Matrix

namespace Hessian.Sigma

/-- A local proof of the root count in Mathlib's
`Analysis.Calculus.LocalExtr.Polynomial`, using the multiplicity inequality
on the old roots and Rolle's theorem to count the new roots. -/
private theorem root_count (p : ℝ[X]) (hd : p.derivative ≠ 0) :
    p.roots.card ≤ p.derivative.roots.card + 1 := by
  let X := p.roots.toFinset
  let Y := p.derivative.roots.toFinset
  have hp : p ≠ 0 := fun he => hd (by rw [he, derivative_zero])
  have hr : X.card ≤ (Y \ X).card + 1 := by
    apply Finset.card_le_sdiff_of_interleaved
    intro x hx y hy hxy _
    have h (z) (hz : z ∈ X) : p.eval z = 0 :=
      (mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
    obtain ⟨z, hz, hzero⟩ := exists_deriv_eq_zero hxy p.continuousOn
      ((h x hx).trans (h y hy).symm)
    exact ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hd).mpr (by rwa [IsRoot, ← p.deriv])), hz⟩
  have hold : p.roots.card ≤ (∑ x ∈ X, p.derivative.roots.count x) + X.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [count_roots, count_roots]
    have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity p x
    omega
  have hnew : (Y \ X).card ≤ ∑ y ∈ Y \ X, p.derivative.roots.count y := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y hy =>
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
  have htotal : (∑ x ∈ X, p.derivative.roots.count x) +
      (∑ y ∈ Y \ X, p.derivative.roots.count y) = p.derivative.roots.card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    exact Multiset.sum_count_eq_card fun _ hx =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)
  omega

/-- Rolle's theorem counted with multiplicities. -/
private theorem derivative_splits {p : ℝ[X]} (hp : p.Splits) :
    p.derivative.Splits := by
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  by_cases he : p.derivative = 0
  · simp [he]
  have h := root_count p he
  rw [← hp.natDegree_eq_card_roots] at h
  exact (natDegree_derivative_le _).trans (by omega)

theorem hasse_splits {p : ℝ[X]} (hp : p.Splits) (m : ℕ) :
    (hasseDeriv m p).Splits := by
  have h : (derivative^[m] p).Splits := by
    induction m with
    | zero => exact hp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact derivative_splits ih
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul] at h
  have hc : C (m.factorial : ℝ) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  apply (splits_mul_iff_right hc (Splits.C _)).mp
  rwa [map_natCast]

/-- For each real symmetric matrix, the restriction of σ_d to the line in
the identity direction is a nonzero polynomial splitting over ℝ. -/
theorem real_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : d ≤ Fintype.card ι) {A : Matrix ι ι ℝ} (ha : Aᵀ = A) :
    ∃ p : Polynomial ℝ, p.Splits ∧ p ≠ 0 ∧
      ∀ t : ℝ, p.eval t = MatrixPart.sigma (A + t • 1) d := by
  have hsym : (-A).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, ha]
  refine ⟨hasseDeriv (Fintype.card ι - d) (-A).charpoly,
    hasse_splits hsym.splits_charpoly _, ?_, ?_⟩
  · intro h
    have he := congrArg (fun q : ℝ[X] => q.coeff d) h
    have hm := (-A).charpoly_monic.coeff_natDegree
    rw [charpoly_natDegree_eq_dim] at hm
    change (hasseDeriv _ _).coeff d = (0 : ℝ[X]).coeff d at he
    rw [hasseDeriv_coeff, Nat.add_sub_of_le hd, hm, mul_one, coeff_zero] at he
    exact (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le _ _))).ne' he
  · intro t
    have hshift : -(A + t • 1) = -A - scalar ι t := by
      rw [neg_add, smul_one_eq_diagonal, scalar_apply, sub_eq_add_neg]
    rw [sigma_charpoly _ hd, hshift, charpoly_sub_scalar, ← taylor_apply, taylor_coeff]

end Hessian.Sigma
