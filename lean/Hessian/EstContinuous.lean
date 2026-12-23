import Hessian.EstLocal
import Hessian.EstSigned

/-! Continuous compactly supported tests for the Hessian measures and the
diagonal weighted limit. The tests may have either sign. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian

namespace Verified
variable {n k : ℕ} {Ω : Set (Point n)}

/-- The local L¹ limit determines all signed compactly supported test integrals. -/
theorem continuous_tests (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {u : ℕ → FieldOn Ω} {v : FieldOn Ω} (hu : ∀ i, Phi k (u i)) (hv : Phi k v)
    (hl : LocalL1 (dx Ω) u v) {φ : Ω → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x ∂hessianMeasure k (u i)) atTop
      (𝓝 (∫ x, φ x ∂hessianMeasure k v)) := by
  let _ := (hessian_graph hk hkn hΩ hv).radon.1
  exact ((local_background hk hkn hΩ).continuity hΩ hu hv hl).tendsto_signed
    (fun i => (hessian_graph hk hkn hΩ (hu i)).radon.1) hc hs

private theorem density_finite {μ : Measure Ω} [IsFiniteMeasureOnCompacts μ]
    {f : FieldOn Ω} (hf : Phi k f) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun x => (f x).toENNReal)) := by
  constructor
  intro K hK
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,_,hx⟩ := (hf.upper.upperSemicontinuousOn K).exists_isMaxOn h hK
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono (g := fun _ => (f x).toENNReal) measurable_const
    (fun _ hy => EReal.toENNReal_le_toENNReal (hx hy))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
    (EReal.toENNReal_ne_top_iff.mpr (hf.noTop x))) hK.measure_lt_top

/-- The diagonal weighted limit tested against an arbitrary real continuous
function of compact support. -/
theorem moving_tests (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {a b : ℕ → FieldOn Ω} {f g : FieldOn Ω} (hf : Phi k f) (hg : Phi k g)
    (ha : Locality.Decreases k a f) (hb : Locality.Decreases k b g)
    (hn : ∀ x, 0 ≤ f x) (hbound : ∀ K : Set Ω, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal))
    {φ : Ω → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x ∂(hessianMeasure k (b i)).withDensity
      (fun y => (a i y).toENNReal)) atTop
      (𝓝 (∫ x, φ x ∂(hessianMeasure k g).withDensity (fun y => (f y).toENNReal))) := by
  let _ := (hessian_graph hk hkn hΩ hg).radon.1
  let _ := density_finite (μ := hessianMeasure k g) hf
  apply (diagonal_weighted hk hkn hΩ hf hg ha hb hn hbound).tendsto_signed _ hc hs
  intro i
  let _ := (hessian_graph hk hkn hΩ (hb.admissible i)).radon.1
  exact density_finite (ha.admissible i)

/-- Equivalently, the moving weight can be written inside the integral. -/
theorem moving_integrals (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {a b : ℕ → FieldOn Ω} {f g : FieldOn Ω} (hf : Phi k f) (hg : Phi k g)
    (ha : Locality.Decreases k a f) (hb : Locality.Decreases k b g)
    (hn : ∀ x, 0 ≤ f x) (hbound : ∀ K : Set Ω, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal))
    {φ : Ω → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x * (a i x).toReal ∂hessianMeasure k (b i)) atTop
      (𝓝 (∫ x, φ x * (f x).toReal ∂hessianMeasure k g)) := by
  have he (μ : Measure Ω) {w : FieldOn Ω} (hw : Phi k w) (hp : ∀ x, 0 ≤ w x) :
      (∫ x, φ x ∂μ.withDensity (fun y => (w y).toENNReal)) = ∫ x, φ x * (w x).toReal ∂μ := by
    have hm : Measurable (fun y => (w y).toENNReal) :=
      EReal.continuous_toENNReal.measurable.comp hw.upper.measurable
    rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun x =>
      lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mpr (hw.noTop x)))]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [EReal.toReal_toENNReal (hp x), smul_eq_mul, mul_comm])
  have ht := moving_tests hk hkn hΩ hf hg ha hb hn hbound hc hs
  rw [he _ hf hn] at ht
  exact ht.congr fun i => he _ (ha.admissible i) (fun x => (hn x).trans (ha.limit_le i x))

end Verified
end Hessian
