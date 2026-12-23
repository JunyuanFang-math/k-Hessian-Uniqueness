import Hessian.EstForm

/-! A convex perturbation of the weight absorbs the gradient of the cutoff
in the comparison of mixed Hessian measures. -/
open MeasureTheory Set Filter Topology Matrix
open Hessian.MatrixPart
noncomputable section
namespace TW2
variable {n k j : ℕ}

def weightedTest (χ z : FieldFn n) (δ : ℝ) (x : Space n) :=
  (χ x)^2 * (z x + δ * (z x)^2)

variable {U W : Set (Space n)} {χ z : FieldFn n} {x : Space n}

private theorem product_entry (hU : IsOpen U) (hf : ContDiffOn ℝ 2 χ U)
    (hg : ContDiffOn ℝ 2 z U) (hx : x ∈ U) (i l : Fin n) :
    hess (χ*z) x i l = hess χ x i l * z x + χ x * hess z x i l +
      dir (basisVec i) χ x * dir (basisVec l) z x +
      dir (basisVec l) χ x * dir (basisVec i) z x := by
  have hf' := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg' := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h₁ := (dir_cd hU hf (basisVec l)).mul hg'
  have h₂ := hf'.mul (dir_cd hU hg (basisVec l))
  have he : dir (basisVec l) (χ*z) =ᶠ[𝓝 x]
      (fun y => dir (basisVec l) χ y * z y) + (fun y => χ y * dir (basisVec l) z y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact dir_prod hU hf' hg' hy l
  rw [← dir_dir hU (show ContDiffOn ℝ 2 (χ*z) U from hf.mul hg) hx]
  have h (e : Space n) : dir e (dir (basisVec l) (χ*z)) x =
      dir e (fun y => dir (basisVec l) χ y * z y) x +
      dir e (fun y => χ y * dir (basisVec l) z y) x := by
    change fderiv ℝ (dir (basisVec l) (χ*z)) x e = _
    rw [he.fderiv_eq, fderiv_add ((h₁.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
      ((h₂.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)]
    rfl
  rw [h, dir_prod hU (dir_cd hU hf _) hg' hx, dir_prod hU hf' (dir_cd hU hg _) hx,
    dir_dir hU hf hx, dir_dir hU hg hx]
  ring

private theorem square_dir (hU : IsOpen U) (hf : ContDiffOn ℝ 2 χ U)
    (hx : x ∈ U) (i : Fin n) :
    dir (basisVec i) (χ*χ) x = 2 * χ x * dir (basisVec i) χ x := by
  have hf' := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  change dir (basisVec i) (fun y => χ y * χ y) x = _
  rw [dir_prod hU hf' hf' hx]
  ring

private theorem weight_dir (hU : IsOpen U) (hz : ContDiffOn ℝ 2 z U)
    (hx : x ∈ U) (δ : ℝ) (i : Fin n) :
    dir (basisVec i) (z + δ • (z*z)) x = (1 + 2*δ*z x) * dir (basisVec i) z x := by
  have hd := (hz.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have h' : DifferentiableAt ℝ (z*z) x := hd.mul hd
  have he : dir (basisVec i) (z + δ • (z*z)) x =
      dir (basisVec i) z x + δ * dir (basisVec i) (z*z) x := by
    unfold dir
    rw [fderiv_add hd (h'.const_smul δ), fderiv_const_smul h' δ]
    rfl
  rw [he, square_dir hU hz hx]
  ring

private theorem weight_entry (hU : IsOpen U) (hz : ContDiffOn ℝ 2 z U)
    (hx : x ∈ U) (δ : ℝ) (i l : Fin n) :
    hess (z + δ • (z*z)) x i l = (1+2*δ*z x) * hess z x i l +
      2*δ * (dir (basisVec i) z x * dir (basisVec l) z x) := by
  have hsq : ContDiffOn ℝ 2 (z*z) U := hz.mul hz
  have ht : ContDiffOn ℝ 2 (δ • (z*z)) U := contDiffOn_const.smul hsq
  rw [hess_add hU hz ht hx, hess_smul hU hsq hx, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, product_entry hU hz hz hx]
  ring

/-- Completing a square before contraction keeps both mixed terms together. -/
private theorem weight_identity (hU : IsOpen U) (hc : ContDiff ℝ 2 χ)
    (hz : ContDiffOn ℝ 2 z U) (hx : x ∈ U) (δ : ℝ) (A : Mat n) (j : ℕ) :
    let p := fun i => δ*χ x*dir (basisVec i) z x + (1+2*δ*z x)*dir (basisVec i) χ x
    δ * tap j A (hess (weightedTest χ z δ) x) +
      2 * (1+2*δ*z x)^2 * pairing j A χ χ x =
    δ * (z x+δ*(z x)^2) * tap j A (hess (χ*χ) x) +
      δ * (χ x)^2 * (1+2*δ*z x) * tap j A (hess z x) +
      2 * (p ⬝ᵥ (tensor A j *ᵥ p)) := by
  have hf : ContDiffOn ℝ 2 (χ*χ) U := hc.contDiffOn.mul hc.contDiffOn
  have hs : ContDiffOn ℝ 2 (z*z) U := hz.mul hz
  have hg : ContDiffOn ℝ 2 (z + δ • (z*z)) U := hz.add (contDiffOn_const.smul hs)
  have he : weightedTest χ z δ = (χ*χ) * (z + δ • (z*z)) := by
    funext y
    simp only [weightedTest, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
  dsimp only
  rw [he]
  simp only [tap, pairing, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [product_entry hU hf hg hx, square_dir hU hc.contDiffOn hx, square_dir hU hc.contDiffOn hx,
    weight_dir hU hz hx, weight_dir hU hz hx, weight_entry hU hz hx]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem tap_bound (hkn : k ≤ n) (hj : j < k) {A : Mat n} (ha : Cone k A)
    (B : Mat n) {D : ℝ} (hD : (∑ i, ∑ l, |B i l|) ≤ D) :
    |tap j A B| ≤ n * minors j A * D := by
  have hm : 0 ≤ minors j A := by
    cases j with
    | zero => exact zero_le_one
    | succ j => exact ha.2 _ (Nat.succ_pos _) hj.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ n * minors j A))
  rw [tap, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (tensor_entry_le hkn hj ha i l) (abs_nonneg _)

/-- The constant is uniform in the weight and the matrix, including at points
where the cutoff vanishes. -/
theorem weighted_lower_pair (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U) (hW : Interior W U)
    (hc : ContDiff ℝ 2 χ) {δ : ℝ} (hd : 0 < δ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : FieldFn n, SmoothK k U z → ∀ x ∈ W,
      0 ≤ z x → z x ≤ L → ∀ A : Mat n, Cone k A →
        -(C * minors j A) ≤ tap j A (hess (weightedTest χ z δ) x) := by
  have hcc : ContDiff ℝ 2 (χ*χ) := hc.mul hc
  have ht : ContinuousOn (fun x => ∑ i, ∑ l, |hess (χ*χ) x i l|) (closure W) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      ((hess_entry_cont isOpen_univ hcc.contDiffOn i l).mono (subset_univ _)).abs
  obtain ⟨D,hD⟩ := hW.compact.bddAbove_image ht
  obtain ⟨r,hr⟩ := hW.compact.exists_bound_of_continuousOn
    (hc.continuous_fderiv (by norm_num)).continuousOn
  let B := δ*(|L|+δ*|L|^2)*n*|D| + 2*(1+2*δ*|L|)^2*(n:ℝ)^3*|r|^2
  refine ⟨B / δ, by unfold B; positivity, ?_⟩
  intro z hz x hx hz₀ hL A ha
  have hx' := hW.sub hx
  have hv : 0 ≤ minors j A := by
    cases j with
    | zero => exact zero_le_one
    | succ j => exact ha.2 _ (Nat.succ_pos _) hj.le
  have hd' : (∑ i, ∑ l, |hess (χ*χ) x i l|) ≤ |D| :=
    (hD ⟨x,subset_closure hx,rfl⟩).trans (le_abs_self _)
  have hr' : ‖fderiv ℝ χ x‖ ≤ |r| := (hr x (subset_closure hx)).trans (le_abs_self _)
  have hL' := hL.trans (le_abs_self L)
  have h₁ : -(δ * (z x+δ*(z x)^2) * tap j A (hess (χ*χ) x)) ≤
      δ*(|L|+δ*|L|^2)*(n * minors j A * |D|) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ * (z x+δ*(z x)^2))]
    refine mul_le_mul ?_ (tap_bound hkn hj ha _ hd') (abs_nonneg _) (by positivity)
    gcongr
  have h₂ : 2 * (1+2*δ*z x)^2 * pairing j A χ χ x ≤
      2*(1+2*δ*|L|)^2*((n:ℝ)^3*|r|^2*minors j A) := by
    refine mul_le_mul ?_ (pairing_bound hkn hj ha (abs_nonneg _) hr')
      (pairing_nonneg hkn hj ha _ _) (by positivity)
    gcongr
  let p := fun i => δ*χ x*dir (basisVec i) z x + (1+2*δ*z x)*dir (basisVec i) χ x
  have hp := Hessian.Divergence.form_nonneg (tensor_psd hkn hj ha) p
  have hz' := mul_nonneg (show 0 ≤ δ * (χ x)^2 * (1+2*δ*z x) by positivity)
    (tap_pos hkn hj ha (hz.2 x hx'))
  have he := weight_identity hU hc hz.1 hx' δ A j
  dsimp only at he
  rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hd]
  unfold B
  dsimp only [p] at hp
  linarith only [he,hp,hz',h₁,h₂]

end TW2
