import Hessian.Divergence

/-!
# The field X(x)x in Lemma 3.2

The product rule and its consequence for the trace require neither symmetry
nor a sign assumption on B. The divergence of B is taken column by column.
-/

namespace Hessian.Flux
open Hessian.Divergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def V (B : ι → ι → EuclideanSpace ℝ ι → ℝ) (i : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, B i j x * x j

variable {B : ι → ι → EuclideanSpace ℝ ι → ℝ}

omit [DecidableEq ι] in
theorem contDiff_V (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (i : ι) :
    ContDiff ℝ 1 (V B i) := by
  unfold V
  apply ContDiff.sum
  intro j _
  exact (hB i j).mul (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

theorem continuous_columnDiv (hB : ∀ i j, ContDiff ℝ 1 (B i j)) :
    Continuous (columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) B) := by
  apply continuous_pi
  intro j
  unfold columnDiv
  apply continuous_finsetSum
  intro i _
  exact ((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_divNorm (hB : ∀ i j, ContDiff ℝ 1 (B i j)) :
    Continuous (fun x => ‖(WithLp.toLp 2 (columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) B x) : EuclideanSpace ℝ ι)‖) := by
  have h := continuous_columnDiv hB
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq, PiLp.toLp_apply, dotProduct]
    using (h.dotProduct h).sqrt

theorem directional (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (V B i) x (EuclideanSpace.single i (1 : ℝ)) =
    B i i x + ∑ j, fderiv ℝ (B i j) x (EuclideanSpace.single i (1 : ℝ)) * x j := by
  have hd (j : ι) := (hB i j).differentiable one_ne_zero x
  have he (j : ι) : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι => y j) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).differentiableAt
  have hx (j : ι) : fderiv ℝ (fun y : EuclideanSpace ℝ ι => y j) x (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 := by
    change fderiv ℝ (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ) x _ = _
    rw [ContinuousLinearMap.fderiv]
    change (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ ι) j = _
    rw [PiLp.single_apply]
  have hg (j : ι) : fderiv ℝ (fun y => B i j y * y j) x (EuclideanSpace.single i (1 : ℝ)) =
      B i j x * (if j = i then 1 else 0) + fderiv ℝ (B i j) x (EuclideanSpace.single i (1 : ℝ)) * x j := by
    rw [fderiv_fun_mul (hd j) (he j)]
    simp [hx j, mul_comm]
  unfold V
  rw [fderiv_fun_sum (A := fun j y => B i j y * y j) (fun j _ => (hd j).mul (he j))]
  simp only [sum_apply, hg, Finset.sum_add_distrib]
  simp

theorem divergence_eq (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (x : EuclideanSpace ℝ ι) :
    (∑ i, fderiv ℝ (V B i) x (EuclideanSpace.single i (1 : ℝ))) =
    (∑ i, B i i x) + inner ℝ x (WithLp.toLp 2 (columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) B x) : EuclideanSpace ℝ ι) := by
  simp_rw [directional hB]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct, columnDiv, dotProduct, Finset.sum_mul]

theorem trace_le (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (x : EuclideanSpace ℝ ι) :
    (∑ i, B i i x) ≤ (∑ i, fderiv ℝ (V B i) x (EuclideanSpace.single i (1 : ℝ))) +
      ‖x‖ * ‖(WithLp.toLp 2 (columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) B x) : EuclideanSpace ℝ ι)‖ := by
  rw [divergence_eq hB x, add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp
    (neg_le_of_abs_le (abs_real_inner_le_norm _ _)))

open Matrix

omit [DecidableEq ι] in
theorem radial_eq (B : ι → ι → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (∑ i, V B i x * x i) =
      x.ofLp ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ x.ofLp) := by
  rw [dotProduct_comm]
  rfl

omit [DecidableEq ι] in
theorem quadratic_le_of_unit {M : Matrix ι ι ℝ} {c : ℝ}
    (h : ∀ w : ι → ℝ, w ⬝ᵥ w = 1 → w ⬝ᵥ (M *ᵥ w) ≤ c)
    (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ ‖x‖ ^ 2 * c := by
  by_cases hx : x = 0
  · simp [hx]
  have hnorm := norm_pos_iff.mpr hx
  have hxx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, dotProduct, sq]
  have hu : (‖x‖⁻¹ • x.ofLp) ⬝ᵥ (‖x‖⁻¹ • x.ofLp) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, hxx, smul_eq_mul, smul_eq_mul]
    field_simp
  have h' := h _ hu
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, inv_pow] at h'
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hnorm)).mp h'

omit [DecidableEq ι] in
theorem radial_le {d e : ℝ} (hd : 0 < d) (x : EuclideanSpace ℝ ι)
    (h : ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ w) ≤ (∑ i, B i i x) / d + e) :
    d * (∑ i, V B i x * x i) ≤ ‖x‖ ^ 2 * ((∑ i, B i i x) + d * e) := by
  rw [radial_eq]
  apply (mul_le_mul_of_nonneg_left (quadratic_le_of_unit h x) hd.le).trans
  rw [mul_left_comm, mul_add, mul_div_cancel₀ _ hd.ne']

end Hessian.Flux
