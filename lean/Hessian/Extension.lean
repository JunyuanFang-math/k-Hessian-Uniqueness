import Hessian.Model
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Zero extensions of a volume representative and its extended-real
representative from a compact subset of an open coordinate chart. -/
open Filter Topology Set MeasureTheory Metric
noncomputable section
namespace Hessian.Extension

variable {X Y : Type*}

def extended (e : X → Y) (R : Set X) (f : X → EReal) : Y → EReal :=
  Function.extend e (R.indicator f) (fun _ => 0)

def real (e : X → Y) (R : Set X) (f : X → EReal) : Y → ℝ :=
  fun y => (extended e R f y).toReal

variable [MetricSpace X] [MetricSpace Y] {e : X → Y} {R : Set X} {f : X → EReal}
    {x : X} {y : Y}

theorem extended_image (he : IsOpenEmbedding e) (hx : x ∈ R) :
    extended e R f (e x) = f x := by
  rw [extended, he.injective.extend_apply, indicator_of_mem hx]

theorem real_image (he : IsOpenEmbedding e) (hx : x ∈ R) :
    real e R f (e x) = (f x).toReal := by
  rw [real, extended_image he hx]

omit [MetricSpace X] [MetricSpace Y] in
theorem outside (hy : y ∉ e '' R) : extended e R f y = 0 := by
  unfold extended
  by_cases h : ∃ x, e x = y
  · have h' : h.choose ∉ R := fun hx => hy ⟨_, hx, h.choose_spec⟩
    rw [Function.extend, dite_eq_left h, indicator_of_notMem h']
  · exact Function.extend_apply' _ _ y h

theorem nonpos (he : IsOpenEmbedding e) (hn : ∀ x ∈ R, f x ≤ 0) :
    ∀ y, real e R f y ≤ 0 := by
  intro y
  apply EReal.toReal_nonpos
  by_cases hy : y ∈ e '' R
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [extended_image he hx]
    exact hn x hx
  · exact (outside hy).le

theorem usc (he : IsOpenEmbedding e) (hx : x ∈ interior R)
    (hu : UpperSemicontinuousAt f x) : UpperSemicontinuousAt (extended e R f) (e x) := by
  intro b hb
  rw [extended_image he (interior_subset hx)] at hb
  rw [← he.map_nhds_eq, eventually_map]
  filter_upwards [hu b hb, mem_interior_iff_mem_nhds.mp hx] with y hy hym
  rwa [extended_image he hym]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {V : Measure X} {W : Measure Y}

theorem measurable_extended (he : IsOpenEmbedding e) (hR : IsCompact R) (hf : Measurable f) :
    Measurable (extended e R f) :=
  he.measurableEmbedding.measurable_extend (hf.indicator hR.measurableSet) measurable_const

theorem measurable (he : IsOpenEmbedding e) (hR : IsCompact R) (hf : Measurable f) :
    Measurable (real e R f) :=
  (measurable_extended he hR hf).ereal_toReal

theorem integrable (he : IsOpenEmbedding e) (hvol : V.map e = W.restrict (range e))
    (hR : IsCompact R) (hi : IntegrableOn (fun x => (f x).toReal) R V) :
    Integrable (real e R f) W := by
  have hr := he.isOpen_range.measurableSet
  have hid : (range e).indicator (real e R f) = real e R f := by
    ext y
    by_cases hy : y ∈ range e
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, real, outside (fun h => hy (image_subset_range _ _ h))]
      simp
  rw [← hid, integrable_indicator_iff hr, IntegrableOn, ← hvol,
    he.measurableEmbedding.integrable_map_iff]
  have hid' : real e R f ∘ e = R.indicator (fun x => (f x).toReal) := by
    ext x
    simp only [Function.comp_apply, real, extended, he.injective.extend_apply]
    by_cases hx : x ∈ R <;> simp [hx]
  rw [hid', integrable_indicator_iff hR.measurableSet]
  exact hi

theorem locallyIntegrable (he : IsOpenEmbedding e) (hvol : V.map e = W.restrict (range e))
    (hR : IsCompact R) (hi : IntegrableOn (fun x => (f x).toReal) R V) :
    LocallyIntegrable (real e R f) W :=
  (integrable he hvol hR hi).locallyIntegrable

theorem ae_eq (he : IsOpenEmbedding e) (hvol : V.map e = W.restrict (range e))
    (ha : ∀ᵐ x ∂V, f x ≠ ⊥) (ht : ∀ x, f x ≠ ⊤) :
    ∀ᵐ y ∂W, (real e R f y : EReal) = extended e R f y := by
  have h : ∀ᵐ y ∂W.restrict (range e), (real e R f y : EReal) = extended e R f y := by
    rw [← hvol, he.measurableEmbedding.ae_map_iff]
    filter_upwards [ha] with x hx
    simp only [real, extended, he.injective.extend_apply]
    by_cases hxr : x ∈ R
    · rw [indicator_of_mem hxr, EReal.coe_toReal (ht x) hx]
    · simp [hxr]
  filter_upwards [(ae_restrict_iff' he.isOpen_range.measurableSet).mp h] with y hy
  by_cases hmem : y ∈ range e
  · exact hy hmem
  · rw [real, outside (fun h => hmem (image_subset_range _ _ h))]
    simp

theorem pole (he : IsOpenEmbedding e) (hvol : V.map e = W.restrict (range e))
    (hx : x ∈ interior R) (hu : UpperSemicontinuousAt f x) (hp : f x = ⊥)
    (ha : ∀ᵐ x ∂V, f x ≠ ⊥) (ht : ∀ x, f x ≠ ⊤) (r : ℝ) :
    ∃ z : Y → EReal, UpperSemicontinuousAt z (e x) ∧ z (e x) = ⊥ ∧
      ∀ᵐ y ∂W.restrict (ball (e x) r), (real e R f y : EReal) = z y :=
  ⟨extended e R f, usc he hx hu, (extended_image he (interior_subset hx)).trans hp,
    ae_restrict_of_ae (ae_eq he hvol ha ht)⟩

end Hessian.Extension
