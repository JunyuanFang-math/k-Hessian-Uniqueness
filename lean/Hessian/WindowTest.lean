import Hessian.EstTW3Port
import Hessian.ConeIntegral
import Hessian.Locality

/-! Signed test convergence on a fixed compact window. Only eventual
regularity on each compact subset is needed. There is no assumption on
the Hessian densities of the extensions outside these windows. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian

section Tests
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
    {ρ : ℕ → Measure X} {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {φ : X → ℝ}

private theorem window_positive (h : LocalWeak ρ μ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    Tendsto (fun i => ∫ x, φ x ∂ρ i) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let ψ (x : X) := ENNReal.ofReal (φ x)
  have hψ : Continuous ψ := ENNReal.continuous_ofReal.comp hc
  have he (ν : Measure X) : (∫ x, φ x ∂ν) = (ν.withDensity ψ univ).toReal := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hc.aestronglyMeasurable
  have hf : μ.withDensity ψ univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [show (∫⁻ x, ψ x ∂μ) = ENNReal.ofReal (∫ x, φ x ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
        (Eventually.of_forall hn)).symm]
    exact ENNReal.ofReal_ne_top
  have hK (ν : Measure X) : ν.withDensity ψ (tsupport φ) = ν.withDensity ψ univ := by
    rw [withDensity_apply _ (isClosed_tsupport φ).measurableSet,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← lintegral_indicator (isClosed_tsupport φ).measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [ψ,image_eq_zero_of_notMem_tsupport hx,ENNReal.ofReal_zero]
  have hl := h.decreasing_lower (a := fun _ => ψ) hψ
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => le_rfl) isOpen_univ
  have hu := h.decreasing_upper (a := fun _ => ψ) (f := ψ) (fun _ => hψ)
    (fun _ _ => ENNReal.ofReal_ne_top) (fun _ _ _ => le_rfl)
    (fun _ => tendsto_const_nhds) _ hs.isCompact
  simp_rw [hK] at hu
  simp_rw [he]
  exact (ENNReal.tendsto_toReal hf).comp (tendsto_of_le_liminf_of_limsup_le hl hu)

/-- Portmanteau convergence on compact windows implies convergence
for signed tests even when an approximating measure is not locally finite. -/
theorem LocalWeak.signed_window (h : LocalWeak ρ μ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x ∂ρ i) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let p := fun x => max (φ x) 0
  let q := fun x => max (-φ x) 0
  have hp : Continuous p := hc.max continuous_const
  have hq : Continuous q := hc.neg.max continuous_const
  have hsp : HasCompactSupport p := hs.comp_left (g := fun t => max t 0) (by simp)
  have hsq : HasCompactSupport q := hs.comp_left (g := fun t => max (-t) 0) (by simp)
  have he (ν : Measure X) (hν : ν (tsupport φ) < ∞) :
      (∫ x, p x ∂ν) - (∫ x, q x ∂ν) = ∫ x, φ x ∂ν := by
    let S := tsupport φ
    let _ : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr hν.ne
    have hz (x) (hx : x ∉ S) := image_eq_zero_of_notMem_tsupport (f := φ) hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := p) (s := S)
        (fun x hx => by simp [p,hz x hx]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := q) (s := S)
        (fun x hx => by simp [q,hz x hx]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← integral_sub (hp.integrable_of_hasCompactSupport hsp)
        (hq.integrable_of_hasCompactSupport hsq)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change max (φ x) 0 - max (-φ x) 0 = φ x
    rcases le_total (φ x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  have ht := (window_positive h hp hsp (fun _ => le_max_right _ _)).sub
    (window_positive h hq hsq (fun _ => le_max_right _ _))
  rw [he μ hs.isCompact.measure_lt_top] at ht
  apply ht.congr'
  filter_upwards [(limsup_le_iff).mp (h.1 _ hs.isCompact) ∞ hs.isCompact.measure_lt_top] with i hi
  exact he _ hi

end Tests

namespace Reg
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {τ : Measure Ω} {w : ℕ → Point n → ℝ}

/-- Test a smooth approximation in the original coordinates. -/
theorem window_test (hk : 1 ≤ k) (_hΩ : IsOpen Ω) (hg : HasHessian k u τ)
    (hw : Approximates k u w) {ψ : Ω → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, ψ x * F k (w i) x.val ∂dx Ω) atTop (𝓝 (∫ x, ψ x ∂τ)) := by
  let _ := hg.radon.1
  apply ((hg.weak _ hw).signed_window hc hs).congr'
  let K := tsupport ψ
  have hm := (isClosed_tsupport ψ).measurableSet
  filter_upwards [hw.2 K hs.isCompact] with i hi
  have hh : ContinuousOn (hessian (w i)) (Subtype.val '' K) := by
    apply ConeIntegral.hess_cont
    rintro _ ⟨x,hx,rfl⟩
    exact (hi x hx).1
  have hf : ContinuousOn (fun x : Ω => F k (w i) x.val) K := by
    simp only [F,Sigma.sigma_eq]
    exact (MatrixPart.continuous_sigma k).comp_continuousOn
      (hh.comp continuous_subtype_val.continuousOn (mapsTo_image _ _))
  have hmeas := (hf.aemeasurable (μ := dx Ω) hm).ennreal_ofReal
  have htop : ∀ᵐ x ∂(dx Ω).restrict K, ENNReal.ofReal (F k (w i) x.val) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hz (x) (hx : x ∉ K) := image_eq_zero_of_notMem_tsupport (f := ψ) hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, smoothMeasure,
    restrict_withDensity hm, integral_withDensity_eq_integral_toReal_smul₀ hmeas htop,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x => ψ x * F k (w i) x.val) (fun x hx => by rw [hz x hx,zero_mul])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [ENNReal.toReal_ofReal (show 0 ≤ F k (w i) x.val from (hi x hx).2 k hk le_rfl),
    smul_eq_mul,mul_comm]

end Reg
end Hessian
