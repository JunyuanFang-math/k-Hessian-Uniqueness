import Hessian.Model
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! From Cauchy convergence on continuous compactly supported tests to
the compact and open set bounds for local weak convergence. We require
integrability of each test only from some index depending on that test. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal CompactlySupported
noncomputable section
namespace Hessian

private theorem test_between {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : C_c(X, ℝ), ∀ ν : Measure X, Integrable φ ν →
      ν K ≤ ENNReal.ofReal (∫ x, φ x ∂ν) ∧ ENNReal.ofReal (∫ x, φ x ∂ν) ≤ ν U := by
  obtain ⟨f,h1,hc,hs,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  refine ⟨⟨f,hasCompactSupport_def.mpr hc⟩,fun ν hi => ?_⟩
  change ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν) ∧ ENNReal.ofReal (∫ x, f x ∂ν) ≤ ν U
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable f ν from hi)
    (Eventually.of_forall fun x => (hb x).1)]
  constructor
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    apply indicator_le
    intro x hx
    simp [h1 hx]
  · rw [← lintegral_indicator_one hU.measurableSet]
    apply lintegral_mono
    apply le_indicator
    · intro x _
      simpa using ENNReal.ofReal_le_ofReal (hb x).2
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hx (hs h))]

theorem localWeak_of_test_limits {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : ℕ → Measure X} {μ : Measure X} (hμ : Radon μ)
    (ht : ∀ φ : C_c(X, ℝ), ∀ᶠ i in atTop, Integrable φ (ρ i))
    (h : ∀ φ : C_c(X, ℝ), Tendsto (fun i => ∫ x, φ x ∂ρ i) atTop (𝓝 (∫ x, φ x ∂μ))) :
    LocalWeak ρ μ := by
  let _ := hμ.1
  let _ := hμ.2.1
  let _ := hμ.2.2
  constructor
  · intro K hK
    rw [K.measure_eq_iInf_isOpen μ]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨φ,hφ⟩ := test_between hK hU hKU
    refine le_trans ?_ (hφ μ φ.integrable).2
    rw [← (ENNReal.tendsto_ofReal (h φ)).limsup_eq]
    exact limsup_le_limsup ((ht φ).mono fun i hi => (hφ (ρ i) hi).1)
  · intro U hU
    rw [hU.measurableSet.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
    obtain ⟨φ,hφ⟩ := test_between hK hU hKU
    refine le_trans (hφ μ φ.integrable).1 ?_
    rw [← (ENNReal.tendsto_ofReal (h φ)).liminf_eq]
    exact liminf_le_liminf ((ht φ).mono fun i hi => (hφ (ρ i) hi).2)

/-- The positive functional is defined only at the limit. This permits
the approximating measures to be infinite even on a compact set at some
early indices. -/
theorem weak_of_tests {n : ℕ} {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    {ρ : ℕ → Measure Ω} (ht : ∀ φ : C_c(Ω, ℝ), ∀ᶠ i in atTop, Integrable φ (ρ i))
    (h : ∀ φ : C_c(Ω, ℝ), CauchySeq (fun i => ∫ x, φ x ∂ρ i)) :
    ∃ μ, Radon μ ∧ LocalWeak ρ μ := by
  let _ := hΩ.locallyCompactSpace
  choose L hL using fun φ => cauchySeq_tendsto_of_complete (h φ)
  let B : C_c(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        apply tendsto_nhds_unique_of_eventuallyEq (hL (f+g)) ((hL f).add (hL g))
        filter_upwards [ht f,ht g] with i hf hg
        simp only [CompactlySupportedContinuousMap.add_apply, integral_add hf hg]
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique_of_eventuallyEq (hL (c • f)) ((hL f).const_mul c)
        filter_upwards with i
        simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] }
  let P : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ B fun f hf =>
    ge_of_tendsto (hL f) (Eventually.of_forall fun _ => integral_nonneg fun x => hf x)
  have hr : Radon (RealRMK.rieszMeasure P) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨_,hr,localWeak_of_test_limits hr ht (fun φ => ?_)⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hL φ

end Hessian
