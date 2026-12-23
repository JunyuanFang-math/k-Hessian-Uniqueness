import Hessian.Mollification

/-! Testing local L¹ convergence against a fixed continuous kernel on
a compact subset of the domain. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Mollification

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {μ : Measure Ω}
    {v : ℕ → Point n → ℝ} {L E : Set Ω} {g : Point n → ℝ}

theorem weighted_limit (hΩ : IsOpen Ω) (hu : HasHessian k u μ) (hv : Approximates k u v)
    (hL : IsCompact L) (hE : IsCompact E) (hLE : L ⊆ E) (hg : Continuous g) :
    Tendsto (fun j => ∫ y in Subtype.val '' L, g y * v j y) atTop
      (𝓝 (∫ y in Subtype.val '' L, g y * Extension.real Subtype.val E u y)) := by
  let K := Subtype.val '' L
  let f := Extension.real Subtype.val E u
  have hk : IsCompact K := hL.image continuous_subtype_val
  have hf : IntegrableOn f K := (extended_integrable hΩ hu hE).integrableOn
  have hcv : ∀ᶠ j in atTop, IntegrableOn (v j) K := by
    filter_upwards [hv.2 L hL] with j hj
    have hcont : ContinuousOn (v j) K := by
      rintro y ⟨x,hx,rfl⟩
      exact (hj x hx).1.continuousAt.continuousWithinAt
    exact hcont.integrableOn_compact hk
  have ht : Tendsto (fun j => ∫⁻ y in K, ENNReal.ofReal |v j y - f y|) atTop (𝓝 0) := by
    refine (hv.1 L hL).congr fun j => ?_
    rw [SmoothIBP.volume_patch hΩ hL]
    exact setLIntegral_congr_fun hL.measurableSet fun x hx => by
      simp only [f,EReal.toReal_coe,Extension.real_image hΩ.isOpenEmbedding_subtypeVal (hLE hx)]
  obtain ⟨C,hC⟩ := (hk.image hg.norm).bddAbove
  have hb := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul C
  rw [ENNReal.toReal_zero,mul_zero] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hcv] with j hj
  have hi := IntegrableOn.continuousOn_mul hg.continuousOn hj hk
  have hj' := IntegrableOn.continuousOn_mul hg.continuousOn hf hk
  have hdiff : IntegrableOn (fun y => |v j y - f y|) K := (hj.sub hf).abs
  have hp : 0 ≤ᵐ[volume.restrict K] (fun y => |v j y - f y|) :=
    Eventually.of_forall fun _ => abs_nonneg _
  change ‖(∫ y in K, g y * v j y) - ∫ y in K, g y * f y‖ ≤
    C * (∫⁻ y in K, ENNReal.ofReal |v j y - f y|).toReal
  rw [← integral_sub hi hj', ← integral_eq_lintegral_of_nonneg_ae hp hdiff.aestronglyMeasurable,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hi.sub hj').norm (hdiff.const_mul C) hk.measurableSet ?_)
  intro y hy
  rw [← mul_sub, norm_mul,Real.norm_eq_abs (v j y - f y)]
  exact mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hy)) (abs_nonneg _)

end Hessian.Mollification


