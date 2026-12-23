import Hessian.Conditional
import Hessian.Entire
import Hessian.Extension
import Hessian.Transport
import Hessian.Restriction
import Hessian.Compose
import Hessian.Capacity

/-! Constant and scaling laws on the original domain. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

theorem LocalWeak.scale {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ρ : ℕ → Measure X} {μ : Measure X} (h : LocalWeak ρ μ)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞) :
    LocalWeak (fun i => c • ρ i) (c • μ) := by
  constructor
  · intro K hK
    have hi := ENNReal.limsup_mul_le' (u := fun _ : ℕ => c) (v := fun i => ρ i K)
      (f := atTop) (Or.inl (by simpa using hc)) (Or.inl (by simpa using hf))
    rw [limsup_const] at hi
    exact hi.trans (mul_le_mul_right (h.1 K hK) c)
  · intro U hU
    have hi := ENNReal.le_liminf_mul (u := fun _ : ℕ => c) (v := fun i => ρ i U) (f := atTop)
    rw [liminf_const] at hi
    exact (mul_le_mul_right (h.2 U hU) c).trans hi

namespace Homogeneity
theorem d2 (f : Point n → ℝ) (x : Point n) (t : ℝ) :
    hessian (t • f) x = t • hessian f x := by
  simp only [hessian, fderiv_const_smul_field]
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) t]
  rfl

theorem smooth (k : ℕ) (Ω : Set (Point n)) (f : Point n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    smoothMeasure k Ω (t • f) = (ENNReal.ofReal t ^ k) • smoothMeasure k Ω f := by
  unfold smoothMeasure F
  rw [← withDensity_smul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  funext x
  rw [d2,Chain.sigma_smul,ENNReal.ofReal_mul (pow_nonneg ht k),ENNReal.ofReal_pow ht]
  rfl

theorem approximate {u : FieldOn Ω} {f : ℕ → Point n → ℝ} (h : Approximates k u f)
    {t : ℝ} (ht : 0 ≤ t) :
    Approximates k (fun x => (t : EReal) * u x) (fun i => t • f i) := by
  constructor
  · intro K hK
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal t) (h.1 K hK)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hl
    refine hl.congr (fun i => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [EReal.toReal_mul, EReal.toReal_coe, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      abs_mul, abs_of_nonneg ht, ENNReal.ofReal_mul ht]
  · intro K hK
    filter_upwards [h.2 K hK] with i hi
    intro x hx
    refine ⟨contDiffAt_const.smul (hi x hx).1, ?_⟩
    rw [d2]
    intro j hj hl
    rw [Chain.sigma_smul]
    exact mul_nonneg (pow_nonneg ht j) ((hi x hx).2 j hj hl)

theorem scale (hΩ : IsOpen Ω) (C : Calculus k Ω M) {u : FieldOn Ω} (hu : Phi k u)
    {t : ℝ} (ht : 0 < t) :
    M (fun x => (t : EReal) * u x) = ENNReal.ofReal t ^ k • M u := by
  let _ := hΩ.locallyCompactSpace
  let _ := (C.graph hu).radon.1
  have hf : ENNReal.ofReal t ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasureOnCompacts (ENNReal.ofReal t ^ k • M u) :=
    ⟨fun _ hK => ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hf) hK.measure_lt_top⟩
  obtain ⟨f,ha⟩ := (C.graph hu).approx
  have hs := C.graph (hu.positive_multiple ht)
  have h := hs.weak _ (approximate ha ht.le)
  simp_rw [smooth k Ω _ ht.le] at h
  exact h.unique (((C.graph hu).weak _ ha).scale
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne') hf) hs.radon (Locality.radon_of_compact _)

theorem laws (hΩ : IsOpen Ω) (C : Calculus k Ω M) (hk : 1 ≤ k) : Normalization k Ω M := by
  refine ⟨?_, fun hu _ ht => ⟨hu.positive_multiple ht, scale hΩ C hu ht⟩⟩
  have hh : Phi k (0 : FieldOn Ω) := Locality.zero_admissible hΩ
  have hz : M 0 = 0 := by
    obtain ⟨f,ha⟩ := (C.graph hh).approx
    have ap := approximate ha (t := 0) le_rfl
    simp only [EReal.coe_zero,zero_mul] at ap
    have h := (C.graph hh).weak (fun i => (0:ℝ) • f i) ap
    simp_rw [smooth k Ω _ (le_refl (0:ℝ)), ENNReal.ofReal_zero,zero_pow (by omega : k ≠ 0),
      zero_smul] at h
    exact Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (by simpa using h.2 _ isOpen_univ))
  intro t
  have ht := Locality.translation hΩ C.graph hh (-t)
  have hb := Locality.add_constant hh (-t)
  simp only [Pi.zero_apply,zero_add,hz] at hb ht
  exact ⟨hb,ht⟩
end Homogeneity
end Hessian
