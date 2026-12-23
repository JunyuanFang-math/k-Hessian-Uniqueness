import Hessian.UnitProjection
import Hessian.UnitStable

/-! The Hessian of an affine projection at a contact point. -/
open Metric Matrix Filter Topology
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
def proj (e : Y) : Y →L[ℝ] Y :=
  ContinuousLinearMap.id ℝ Y - (innerSL ℝ e).smulRight e

omit [DecidableEq ι] in
theorem proj_apply (e w : Y) : proj e w = w - ⟪e,w⟫_ℝ • e := rfl

omit [DecidableEq ι] in
private theorem second_comp {u : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x)
    (y : Y) (P : Y →L[ℝ] Y) (v w : Y) :
    fderiv ℝ (fderiv ℝ (fun z => u (x + P (z - y)))) y v w =
      fderiv ℝ (fderiv ℝ u) x (P v) (P w) := by
  let g (z : Y) := x + P (z-y)
  have hg (z : Y) : HasFDerivAt g P z := by
    exact
      ((P.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).const_add x)
  have he : g y = x := by simp [g]
  have h₁ : fderiv ℝ (u ∘ g) =ᶠ[𝓝 y] fun z => (fderiv ℝ u (g z)).comp P := by
    have hc : Tendsto g (𝓝 y) (𝓝 x) := he ▸ (hg y).continuousAt
    filter_upwards [hc.eventually (hu.eventually (by norm_num))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hg z)).fderiv
  have h₂ : DifferentiableAt ℝ (fderiv ℝ u) (g y) := by
    rw [he]
    exact (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fderiv ℝ (u ∘ g)) y v w = _
  have H := (h₂.hasFDerivAt.comp y (hg y) |>.clm_comp
    (hasFDerivAt_const (𝕜 := ℝ) P y)).fderiv
  simp only [Function.comp_def, he] at H
  rw [h₁.fderiv_eq,H]
  simp

omit [DecidableEq ι] in
def coeffs (e : Y) : Point N := fun i => e ((Fintype.equivFin _).symm i)

private def axis (i : Fin N) : Y :=
  EuclideanSpace.single ((Fintype.equivFin (Unit ⊕ ι)).symm i) 1

omit [DecidableEq ι] in
theorem coeffs_norm (e : Y) : coeffs e ⬝ᵥ coeffs e = ‖e‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  simp only [sq,coeffs]
  exact Fintype.sum_equiv (Fintype.equivFin (Unit ⊕ ι)).symm _ _ (fun _ => rfl)

private theorem expand (e : Y) : e = ∑ i, coeffs e i • axis i := by
  ext a
  obtain ⟨l,rfl⟩ := (Fintype.equivFin (Unit ⊕ ι)).symm.surjective a
  change _ = EuclideanSpace.proj _ (𝕜 := ℝ) (∑ i, coeffs e i • axis i)
  rw [map_sum]
  simp [axis, coeffs, EuclideanSpace.single, PiLp.single_apply]

private theorem expand_proj (e : Y) (i : Fin N) :
    proj e (axis i) =
      ∑ j, ((1 - vecMulVec (coeffs e) (coeffs e)) : Mat N) i j • axis j := by
  have he : ⟪e,axis i⟫_ℝ = coeffs e i := by
    simp [axis,coeffs,EuclideanSpace.inner_single_right]
  rw [proj_apply,he]
  simp only [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply,sub_smul,mul_smul,
    Finset.sum_sub_distrib,← Finset.smul_sum,← expand e]
  simp

theorem coeffs_form (u : Y → ℝ) (x e : Y) :
    coeffs e ⬝ᵥ (D2 u x *ᵥ coeffs e) = fderiv ℝ (fderiv ℝ u) x e e := by
  conv_rhs =>
    rw [expand e]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum, D2, Matrix.of_apply, axis]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem proj_D2 {u : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x) (y e : Y) :
    let P := (1 - vecMulVec (coeffs e) (coeffs e) : Mat N)
    D2 (fun z => u (x + proj e (z-y))) y = P * D2 u x * P := by
  intro P
  ext i j
  change fderiv ℝ (fderiv ℝ _) y (axis i) (axis j) = _
  rw [second_comp hu y (proj e),expand_proj,expand_proj]
  have hs : Pᵀ = P := by simp [P]
  have hp (l : Fin N) : P j l = P l j := congrArg (fun a => a l j) hs
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [←hp l]
  unfold P
  simp only [axis,D2,Matrix.of_apply]
  ring

/-- The affine part of the cost majorant does not contribute to its Hessian. -/
theorem affine_sub_D2 {u : Y → ℝ} (hu : ContDiff ℝ ∞ u) (x : Y)
    (c : ℝ) (l : Y →L[ℝ] ℝ) (b : ℝ) :
    D2 (fun z => u z - (c + l (z-x) + b * ‖z-x‖^2)) x =
      D2 u x - (2*b) • 1 := by
  let g (z : Y) := -(c + l (z-x)) - b
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : fderiv ℝ g = fun _ => -l := by
    funext z
    have h : HasFDerivAt g (-l) z :=
      (((l.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).const_add c).neg).sub_const b
    exact h.fderiv
  have hz : D2 g x = 0 := by ext i j; simp [D2,hd]
  have e : (fun z => u z - (c + l (z-x) + b * ‖z-x‖^2)) = (u+g) + bump x (-(2*b)) := by
    funext z
    simp only [Pi.add_apply,g,bump]
    ring
  have hx : x ∈ Metric.ball (0 : Y) (‖x‖+1) := by simp
  rw [e, perturb_D2 (φ := u + g) ((hu.add hg).contDiffAt.of_le (by simp)),
    Liouville.Euclidean.add hu.contDiffOn hg.contDiffOn hx,hz,add_zero,neg_smul,sub_eq_add_neg]

end Hessian.Reg.Perron
