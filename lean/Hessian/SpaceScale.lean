import Hessian.Liouville
import Hessian.Zoom
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Scaling on balls for Lemma 4.2. The change of variables acts on the
density of the smooth Hessian measure, with the Jacobian corresponding
to the inverse affine map. The pointwise identities for the total
derivative are valid even for arbitrary extensions off the ball. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Zoom Tangent Liouville.Euclidean

section Affine
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem zoom_open_ball (x : X) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    zoom x s ⁻¹' ball 0 R = ball x (s * R) := by
  ext y
  simp only [mem_preimage,mem_ball,sub_zero,zoom,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hs,inv_mul_lt_iff₀ hs,dist_eq_norm]

theorem affine_ball (x : X) {s : ℝ} (hs : 0 < s) (R : ℝ) {y : X} (hy : y ∈ ball 0 R) :
    x + s • y ∈ ball x (s * R) := by
  rw [← zoom_open_ball x hs,mem_preimage,zoom,add_sub_cancel_left,inv_smul_smul₀ hs.ne']
  exact hy

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem zoom_volume (μ : Measure X) [μ.IsAddHaarMeasure] (x : X) {s : ℝ} (hs : 0 < s) :
    μ.map (zoom x s) = ENNReal.ofReal (s ^ Module.finrank ℝ X) • μ := by
  have he : zoom x s = (fun y : X => s⁻¹ • y) ∘ (fun y => -x + y) := by
    ext y
    simp [zoom,sub_eq_add_neg,add_comm]
  rw [he,← Measure.map_map (g := fun y : X => s⁻¹ • y) (f := fun y => -x + y)
    (by fun_prop) (by fun_prop), (measurePreserving_add_left μ (-x)).map_eq,
    Measure.map_addHaar_smul μ (inv_ne_zero hs.ne'),inv_pow,inv_inv,abs_of_pos (pow_pos hs _)]

theorem zoom_density (μ : Measure X) [μ.IsAddHaarMeasure] (x : X) {s : ℝ} (hs : 0 < s)
    (w : X → ℝ≥0∞) :
    (μ.withDensity w).map (zoom x s) = ENNReal.ofReal (s ^ Module.finrank ℝ X) •
      μ.withDensity (fun y => w (x + s • y)) := by
  have hme : MeasurableEmbedding (zoom x s) := by
    have he : zoom x s = ((Homeomorph.addRight (-x)).trans
        (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')) : X ≃ₜ X) := by
      ext y
      change s⁻¹ • (y - x) = s⁻¹ • (y + -x)
      rw [sub_eq_add_neg]
    rw [he]
    exact Homeomorph.measurableEmbedding _
  rw [← withDensity_smul_measure, ← zoom_volume μ x hs]
  ext S hS
  rw [Measure.map_apply hme.measurable hS,withDensity_apply _ (hS.preimage hme.measurable),
    withDensity_apply _ hS,Measure.restrict_map hme.measurable hS,hme.lintegral_map]
  simp only [zoom,smul_inv_smul₀ hs.ne',add_sub_cancel]

omit [FiniteDimensional ℝ X] in
theorem restrict_rescale (μ : Measure X) (x : X) {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    (rescale x s c μ).restrict (ball 0 R) =
      rescale x s c (μ.restrict (ball x (s*R))) := by
  rw [rescale,Measure.restrict_smul,
    Measure.restrict_map (zoom_continuous x s).measurable measurableSet_ball,
    zoom_open_ball x hs,rescale]

end Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => EuclideanSpace ℝ ι

theorem change_D2 (x : Y) (s t d : ℝ) (f : Y → ℝ) (y : Y) :
    D2 (change x s t d f) y = (s^2 / t) • D2 f (x + s • y) := by
  have he : fderiv ℝ (change x s t d f) =
      t⁻¹ • (s • (fun z => fderiv ℝ f (x + s • z))) := by
    have h : change x s t d f = fun z =>
        (t⁻¹ • (fun w => f (x + s • w))) z + d := by
      ext z
      simp [change,div_eq_mul_inv,mul_comm]
    rw [h]
    funext z
    rw [fderiv_add_const, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul (f := fun w => f (x+w)) s,
      fderiv_comp_add_left]
    rfl
  unfold D2
  rw [he, fderiv_const_smul_field (𝕜 := ℝ) (f := s • (fun z => fderiv ℝ f (x + s • z))) t⁻¹,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fun z => fderiv ℝ f (x + s • z)) s, Pi.smul_apply,
    Pi.smul_apply, fderiv_comp_smul (f := fun w => fderiv ℝ f (x+w)) s,fderiv_comp_add_left]
  ext i j
  simp only [Matrix.of_apply,Matrix.smul_apply,
    smul_apply,smul_eq_mul]
  ring

theorem change_op (k : ℕ) (x : Y) (s t d : ℝ) (f : Y → ℝ) (y : Y) :
    op k (change x s t d f) y = (s^2 / t)^k * op k f (x + s • y) := by
  rw [op,change_D2,Chain.sigma_smul,op]

theorem change_cone {x : Y} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (d : ℝ)
    {f : Y → ℝ} {y : Y} (ha : Chain.Admissible k (D2 f (x + s • y))) :
    Chain.Admissible k (D2 (change x s t d f) y) := by
  rw [change_D2]
  exact ha.smul (by positivity)

theorem zoom_jacobian {n : ℕ} (hn : 2*k ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s ^ (n-2*k) * t^k)⁻¹ * s^n = (s^2/t)^k := by
  have he : s^n = s^(n-2*k) * (s^2)^k := by
    rw [← pow_mul, ← pow_add,Nat.sub_add_cancel hn]
  rw [he,div_pow]
  field_simp

/-- Smooth scaling formula. Both sides use only the displayed densities,
so equality holds without regularity assumptions on their extensions. -/
theorem smooth_rescale (hn : 2*k ≤ Module.finrank ℝ Y)
    (x : Y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (d : ℝ) (f : Y → ℝ) :
    volume.withDensity (fun y => ENNReal.ofReal (op k (change x s t d f) y)) =
      rescale x s (factor Y k s t)
        (volume.withDensity (fun y => ENNReal.ofReal (op k f y))) := by
  rw [rescale, zoom_density _ _ hs, smul_smul, factor,
    ← ENNReal.ofReal_mul (by positivity),zoom_jacobian hn hs ht,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  rw [change_op, ENNReal.ofReal_mul (by positivity)]
  rfl

/-- Restriction to the two corresponding balls. -/
theorem smooth_rescale_ball (hn : 2*k ≤ Module.finrank ℝ Y)
    (x : Y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (d R : ℝ) (f : Y → ℝ) :
    (volume.withDensity (fun y => ENNReal.ofReal (op k (change x s t d f) y))).restrict
      (ball 0 R) = rescale x s (factor Y k s t)
        ((volume.withDensity (fun y => ENNReal.ofReal (op k f y))).restrict
          (ball x (s*R))) := by
  rw [smooth_rescale hn x hs ht, restrict_rescale _ x hs]

end Hessian.Reg
