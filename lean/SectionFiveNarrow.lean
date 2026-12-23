import ExistenceResults

/-! Narrow convergence in (5.10). For finite measures on an open subset of
Euclidean space, the local weak and mass conditions used in the level set
proof are equivalent to testing against every bounded continuous function. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal CompactlySupported
noncomputable section
namespace Hessian

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The convergence of the family of level measures in Proposition 5.3. -/
def NarrowTests (layers : ℝ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun t => ∫ x, f x ∂layers t) atTop (𝓝 (∫ x, f x ∂μ))

section Sequences
variable [BorelSpace X] {ρ : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (ρ i)]

/-- The lower bound for open sets yields a lower bound for every continuous
nonnegative integrable function by the layer cake representation. -/
private theorem test_lower {g : X → ℝ} (h : LocalWeak ρ μ)
    (hc : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hi : ∀ ν : Measure X, IsFiniteMeasure ν → Integrable g ν)
    {a : ℝ} (ha : a < ∫ x, g x ∂μ) :
    ∀ᶠ i in atTop, a < ∫ x, g x ∂ρ i := by
  by_cases hneg : a < 0
  · exact Eventually.of_forall fun _ => hneg.trans_le (integral_nonneg hn)
  let ψ (x : X) := ENNReal.ofReal (g x)
  have he (ν : Measure X) [IsFiniteMeasure ν] :
      ν.withDensity ψ univ = ENNReal.ofReal (∫ x, g x ∂ν) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (hi ν inferInstance)
      (Eventually.of_forall hn)).symm
  have hl := h.decreasing_lower (a := fun _ => ψ) (f := ψ)
    (ENNReal.continuous_ofReal.comp hc) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ => le_rfl) isOpen_univ
  simp_rw [he] at hl
  have hlt := (ENNReal.ofReal_lt_ofReal_iff ((not_lt.mp hneg).trans_lt ha)).mpr ha
  filter_upwards [((le_liminf_iff).mp hl) _ hlt] with i hi'
  exact lt_of_not_ge fun hge => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hge)) hi'

/-- Shifting a bounded test to make it nonnegative costs a constant
times the total mass. -/
private theorem test_shift {f : X → ℝ} (h : Narrow ρ μ) (hc : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) {a : ℝ} (ha : a < ∫ x, f x ∂μ) :
    ∀ᶠ i in atTop, a < ∫ x, f x ∂ρ i := by
  have hi (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
    .of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hb x)
  have he (ν : Measure X) [IsFiniteMeasure ν] :
      (∫ x, f x + C ∂ν) = (∫ x, f x ∂ν) + (ν univ).toReal * C := by
    rw [integral_add (hi ν) (integrable_const _), integral_const, measureReal_def, smul_eq_mul]
  obtain ⟨b,hab,hb'⟩ := exists_between ha
  have hlow := test_lower (g := fun x => f x + C) h.1 (hc.add (continuous_const (y := C)))
    (fun x => by have := (abs_le.mp (hb x)).1; linarith)
    (fun ν _ => (hi ν).add (integrable_const C))
    (a := b + (μ univ).toReal * C) (by rw [he]; linarith)
  have htotal : Tendsto (fun i => (ρ i univ).toReal * C) atTop (𝓝 ((μ univ).toReal * C)) :=
    ((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp h.2).mul_const _
  filter_upwards [hlow, htotal.eventually_lt_const
    (show (μ univ).toReal * C < (μ univ).toReal * C + (b-a) by linarith)] with i hl ht
  rw [he] at hl
  linarith

theorem narrow_iff_tests [T2Space X] [LocallyCompactSpace X] (hr : Radon μ) :
    Narrow ρ μ ↔ ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Tendsto (fun i => ∫ x, f x ∂ρ i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  constructor
  · rintro h f hf ⟨C,hC⟩
    refine tendsto_order.mpr ⟨fun _ ha => test_shift h hf hC ha, ?_⟩
    intro b hb
    have neg := test_shift (f := fun x => -f x) h hf.neg (C := C) (fun x => by simpa using hC x)
      (a := -b) (by rw [integral_neg]; exact neg_lt_neg hb)
    simpa only [integral_neg, neg_lt_neg_iff] using neg
  · intro h
    constructor
    · apply localWeak_of_test_limits hr (fun φ => Eventually.of_forall fun _ => φ.integrable)
      intro φ
      apply h φ φ.continuous
      simpa only [Real.norm_eq_abs] using φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    · have h1 := h (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩
      simpa only [integral_const, measureReal_def, smul_eq_mul, mul_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.tendsto_ofReal h1
end Sequences

theorem narrowTests_iff {n : ℕ} {Ω : Set (Point n)} (ho : IsOpen Ω)
    {layers : ℝ → Measure Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hfin : ∀ t : ℝ, 0 < t → IsFiniteMeasure (layers t)) :
    NarrowTests layers μ ↔
      ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop → Narrow (layers ∘ t) μ := by
  let _ := ho.locallyCompactSpace
  have hr : Radon μ := ⟨inferInstance, inferInstance, inferInstance⟩
  constructor
  · intro h t ht ht'
    let _ (i : ℕ) : IsFiniteMeasure ((layers ∘ t) i) := hfin (t i) (ht i)
    exact (narrow_iff_tests hr).mpr fun f hc hb => (h f hc hb).comp ht'
  · intro h f hc hb
    refine tendsto_iff_seq_tendsto.mpr ?_
    intro t ht
    let s (i : ℕ) := max 1 (t i)
    have hs (i : ℕ) : 0 < s i := zero_lt_one.trans_le (le_max_left _ _)
    have he : s =ᶠ[atTop] t := (ht.eventually (eventually_ge_atTop 1)).mono fun _ hi =>
      max_eq_right hi
    let _ (i : ℕ) : IsFiniteMeasure ((layers ∘ s) i) := hfin (s i) (hs i)
    have hs' := (narrow_iff_tests hr).mp (h s hs (ht.congr' he.symm)) f hc hb
    exact hs'.congr' (he.mono fun i hi => by simp [hi])

/-- Condition (ii) of Proposition 5.3, with one family of level measures
and narrow convergence tested directly against bounded continuous functions. -/
def TruncatedTests {n : ℕ} {Ω : Set (Point n)} (k : ℕ) (M : FieldOn Ω → Measure Ω)
    (u : FieldOn Ω) (d s : Measure Ω) : Prop :=
  ∃ layers : ℝ → Measure Ω,
    (∀ t : ℝ, 0 < t → BoundaryClass k M (cut u t) ∧
      IsFiniteMeasure (layers t) ∧ layers t (level u t)ᶜ = 0 ∧
      M (cut u t) = d.restrict (above u t) + layers t) ∧ NarrowTests layers s

theorem truncated_iff_tests {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
    {u : FieldOn Ω} {d s : Measure Ω} [IsFiniteMeasure s] (ho : IsOpen Ω) :
    Truncated k M u d s ↔ TruncatedTests k M u d s := by
  constructor
  · rintro ⟨layers, hl, hn⟩
    exact ⟨layers, hl, (narrowTests_iff ho (fun t ht => (hl t ht).2.1)).mpr hn⟩
  · rintro ⟨layers, hl, hn⟩
    exact ⟨layers, hl, (narrowTests_iff ho (fun t ht => (hl t ht).2.1)).mp hn⟩

end Hessian
