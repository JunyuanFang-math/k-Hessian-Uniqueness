import Stability

/-! Replacing a continuous subsolution on an open patch with the same boundary values.
The Hessian measure on the contact set is controlled by shifted maxima. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω : Set (Point n)}

theorem patch_density (ho : IsOpen Ω) (R : Set Ω) {f : Point n → ℝ}
    (hf : Continuous f) :
    (dx (patch R)).withDensity (fun x => ENNReal.ofReal (f x.val)) =
      Measure.comap (inc R) ((dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val))) := by
  have he := (embedding ho R).measurableEmbedding
  ext A hA
  have hi := he.measurableSet_image' hA
  have hs : inc R '' A ⊆ interior R := by
    rw [← range_inc]
    exact image_subset_range _ _
  rw [he.comap_apply, withDensity_apply _ hi, withDensity_apply _ hA,
    ← Measure.restrict_restrict_of_subset hs, ← volume_map ho R,
    setLIntegral_map (f := fun x : Ω => ENNReal.ofReal (f x.val)) hi
      (hf.comp continuous_subtype_val).measurable.ennreal_ofReal he.measurable,
    preimage_image_eq A he.injective]
  rfl

/-- At a finite tie, the shifted maximum takes the old branch strictly.
The compact upper bound passes its measure to the limit, even at the frontier. -/
private theorem contact_restrict (C : Calculus k Ω (hessianMeasure k)) {R : Set Ω}
    (hr : IsOpen R) {w v : Ω → ℝ} (hw : Phi k (liftField w)) (hv : Phi k (liftField v))
    (hle : ∀ x, w x ≤ v x) (he : ∀ x ∉ R, v x = w x) :
    (hessianMeasure k (liftField w)).restrict Rᶜ ≤ hessianMeasure k (liftField v) := by
  let _ := (C.graph hw).radon.2.1
  have hlim := (C.continuity (fun i => hw.maximum (C.shift hv i).1)
    (hw.maximum hv) (C.approxShift hw hv)).1
  have hle' : liftField w ≤ liftField v := fun x => EReal.coe_le_coe_iff.mpr (hle x)
  rw [sup_eq_right.mpr hle'] at hlim
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.restrict_apply hS, (hS.inter hr.measurableSet.compl).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  have heq (i : ℕ) : hessianMeasure k (liftField w ⊔ shifted (liftField v) i) K =
      hessianMeasure k (liftField w) K := by
    apply C.localEq hw (C.shift hv i).1 K hc.measurableSet
    intro x hx
    change shifted (liftField v) i x < liftField w x
    rw [show liftField w x = liftField v x by simp [liftField,he x (hK hx).2]]
    exact shift_strict _ (hv.noTop x) (EReal.coe_ne_bot _) i
  have hu := hlim K hc
  simp only [heq, limsup_const] at hu
  exact hu.trans (measure_mono (hK.trans inter_subset_left))

private theorem extend_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {e : X → Y} (he : IsOpenEmbedding e) {d : X → ℝ} (hd : Continuous d)
    (ht : Tendsto d (cocompact X) (𝓝 0)) :
    Continuous (Function.extend e d (fun _ => 0)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range e
  · obtain ⟨x,rfl⟩ := hy
    rw [← he.continuousAt_iff]
    simpa only [Function.comp_def,he.injective.extend_apply] using hd.continuousAt (x := x)
  rw [continuousAt_def,Function.extend_apply' _ _ _ hy]
  intro U hU
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp (ht hU)
  have hn : y ∈ (e '' K)ᶜ := fun h => hy (image_subset_range _ _ h)
  filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds hn] with z hz
  change Function.extend e d (fun _ => 0) z ∈ U
  by_cases hz' : z ∈ range e
  · obtain ⟨x,rfl⟩ := hz'
    rw [he.injective.extend_apply]
    exact hs (show x ∈ Kᶜ from fun hx => hz ⟨x,hx,rfl⟩)
  rw [Function.extend_apply' _ _ _ hz']
  exact mem_of_mem_nhds hU

private theorem patch_admissible (ho : IsOpen Ω) {R : Set Ω} (hr : IsOpen R)
    {w v : Ω → ℝ} {p : patch R → ℝ} (hw : Phi k (liftField w))
    (hp : Phi k (liftField p)) (hv : Continuous v)
    (hle : ∀ x, w x ≤ v x) (hi : ∀ y, v (inc R y) = p y) (he : ∀ x ∉ R, v x = w x) :
    Phi k (liftField v) := by
  refine ⟨(continuous_coe_real_ereal.comp hv).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,?_,?_⟩
  · rintro _ _ ⟨x,hx⟩
    exact ⟨x,hx,EReal.coe_ne_bot _⟩
  rintro x c q A hA ⟨hc,ht⟩
  by_cases hx : x ∈ R
  · rw [← hr.interior_eq,← range_inc] at hx
    obtain ⟨y,rfl⟩ := hx
    refine hp.test y c q A hA ⟨?_,?_⟩
    · simpa only [liftField,hi] using hc
    filter_upwards [(embedding ho R).continuous.continuousAt.eventually ht] with z hz
    simp only [liftField,hi] at hz
    exact hz
  · refine hw.test x c q A hA ⟨?_,ht.mono fun y hy => ?_⟩
    · simpa only [liftField,he x hx] using hc
    exact (EReal.coe_le_coe_iff.mpr (hle y)).trans hy

private theorem patch_order (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {R : Set Ω} (hc : IsCompact (closure R)) {f : Point n → ℝ} (hf : Continuous f)
    {w : Ω → ℝ} (hwk : Phi k (liftField w)) (hw0 : ∀ x, w x ≤ 0)
    (hwf : (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) ≤
      hessianMeasure k (liftField w))
    {p : patch R → ℝ} (hpk : Phi k (liftField p))
    (hpf : hessianMeasure k (liftField p) =
      (dx (patch R)).withDensity (fun x => ENNReal.ofReal (f x.val)))
    (htrace : Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0)) :
    ∀ y, w (inc R y) ≤ p y ∧ p y ≤ 0 := by
  have ho' := Restriction.isOpen ho R
  have hb : Bornology.IsBounded (patch R) :=
    (hc.image continuous_subtype_val).isBounded.subset
      (image_mono (interior_subset.trans subset_closure))
  have hw' := admissible ho R hwk
  have hle : liftField w ∘ inc R ≤ liftField p := by
    apply compare_from_max hk hkn ho' hb (maximum_all hk hkn ho') hw' hpk
    · intro δ hδ
      filter_upwards [htrace.eventually_const_lt (neg_neg_of_pos hδ)] with y hy
      change (↑(w (inc R y)) : EReal) ≤ ↑(p y) + ↑δ
      rw [← EReal.coe_add,EReal.coe_le_coe_iff]
      linarith
    · rw [hpf,patch_density ho R hf,(hessian_graph hk hkn ho hwk).patch_eq ho R
        (hessian_graph hk hkn ho' hw')]
      refine Measure.le_iff.mpr fun A _ => ?_
      simp only [(embedding ho R).measurableEmbedding.comap_apply]
      exact Measure.le_iff'.mp hwf _
  have C := (local_laws hk hkn ho').1.calculus ho'
  have hz := (Homogeneity.laws ho' C hk).constant 0
  have h0 : liftField p ≤ constantField (patch R) 0 := by
    apply compare_from_max hk hkn ho' hb (maximum_all hk hkn ho') hpk hz.1
    · intro δ hδ
      filter_upwards [htrace.eventually_lt_const hδ] with y hy
      change (↑(p y) : EReal) ≤ ↑(0 : ℝ) + ↑δ
      rw [← EReal.coe_add,EReal.coe_le_coe_iff]
      linarith [hw0 (inc R y)]
    · rw [hz.2]
      exact bot_le
  exact fun y => ⟨EReal.coe_le_coe_iff.mp (hle y),EReal.coe_le_coe_iff.mp (h0 y)⟩

variable (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (R : Set Ω) (hr : IsOpen R) (hc : IsCompact (closure R))
    (f : Point n → ℝ) (hf : Continuous f) (w : Ω → ℝ) (hw : Continuous w)
    (hwk : Phi k (liftField w)) (hw0 : ∀ x, w x ≤ 0)
    (hwf : (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) ≤
      hessianMeasure k (liftField w))
    (p : patch R → ℝ) (hp : Continuous p) (hpk : Phi k (liftField p))
    (hpf : hessianMeasure k (liftField p) =
      (dx (patch R)).withDensity (fun x => ENNReal.ofReal (f x.val)))
    (htrace : Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0))

include hk hkn ho hr hc hf hw hwk hw0 hwf hp hpk hpf htrace

/-- The local solution raises the subsolution and leaves its values unchanged
outside the patch. The full measure inequality survives on the contact set. -/
theorem local_replace_outside :
    ∃ v : Ω → ℝ, Continuous v ∧ Phi k (liftField v) ∧ (∀ x, w x ≤ v x) ∧
      (∀ x, v x ≤ 0) ∧ (∀ x ∉ R, v x = w x) ∧
      (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) ≤ hessianMeasure k (liftField v) ∧
      (hessianMeasure k (liftField v)).restrict R =
        ((dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val))).restrict R := by
  have he := embedding ho.1 R
  let d := fun y => p y - w (inc R y)
  let v := fun x => w x + Function.extend (inc R) d (fun _ => 0) x
  have hv : Continuous v := hw.add
    (extend_continuous he (hp.sub (hw.comp he.continuous)) htrace)
  have hi (y) : v (inc R y) = p y := by
    simp only [v,he.injective.extend_apply,d]
    ring
  have hrange : range (inc R) = R := (range_inc R).trans hr.interior_eq
  have hout (x) (hx : x ∉ R) : v x = w x := by
    rw [← hrange] at hx
    simp only [v,Function.extend_apply' _ _ _ hx,add_zero]
  have hbound (x) : w x ≤ v x ∧ v x ≤ 0 := by
    by_cases hx : x ∈ R
    · rw [← hrange] at hx
      obtain ⟨y,rfl⟩ := hx
      rw [hi]
      exact patch_order hk hkn ho.1 hc hf hwk hw0 hwf hpk hpf htrace y
    rw [hout x hx]
    exact ⟨le_rfl,hw0 x⟩
  have hle (x) := (hbound x).1
  have hvk := patch_admissible ho.1 hr hwk hpk hv hle hi hout
  have hm : (hessianMeasure k (liftField v)).restrict R =
      ((dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val))).restrict R := by
    have hres := (hessian_graph hk hkn ho.1 hvk).patch_eq ho.1 R
      (hessian_graph hk hkn (Restriction.isOpen ho.1 R) (admissible ho.1 R hvk))
    have heq : liftField v ∘ inc R = liftField p := by
      funext y
      simp only [Function.comp_apply,liftField,hi]
    rw [heq,hpf,patch_density ho.1 R hf] at hres
    have hmap := congrArg (Measure.map (inc R)) hres
    rwa [he.measurableEmbedding.map_comap,he.measurableEmbedding.map_comap,hrange,eq_comm] at hmap
  refine ⟨v,hv,hvk,hle,fun x => (hbound x).2,hout,?_,hm⟩
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  exact glue hr.measurableSet (hm.ge.trans Measure.restrict_le_self)
    ((Measure.restrict_mono_measure hwf _).trans (contact_restrict C hr hwk hvk hle hout))

/-- Existence of a larger subsolution attaining the prescribed density on R. -/
theorem local_replace :
    ∃ v : Ω → ℝ, Continuous v ∧ Phi k (liftField v) ∧ (∀ x, w x ≤ v x) ∧
      (∀ x, v x ≤ 0) ∧
      (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) ≤ hessianMeasure k (liftField v) ∧
      (hessianMeasure k (liftField v)).restrict R =
        ((dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val))).restrict R := by
  obtain ⟨v,hv,hvk,hle,hv0,_,hm⟩ :=
    local_replace_outside hk hkn ho R hr hc f hf w hw hwk hw0 hwf p hp hpk hpf htrace
  exact ⟨v,hv,hvk,hle,hv0,hm⟩

end Hessian.Verified

namespace Hessian.Verified
open Restriction

section RaisedPatch
variable {n k : ℕ} {Ω : Set (Point n)}

/-- A larger local subsolution with the same trace can be pasted into the
original subsolution. We keep its entire measure on the patch. In particular,
we need no equality with the prescribed density inside the patch. -/
theorem raise_patch (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {R : Set Ω} (hr : IsOpen R) {w : Ω → ℝ} (hw : Continuous w)
    (hwk : Phi k (liftField w)) {p : patch R → ℝ} (hp : Continuous p)
    (hpk : Phi k (liftField p)) (hle : ∀ y, w (inc R y) ≤ p y)
    (ht : Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0))
    {ν : Measure Ω} (hwf : ν ≤ hessianMeasure k (liftField w))
    (hpf : ν.comap (inc R) ≤ hessianMeasure k (liftField p)) :
    ∃ v : Ω → ℝ, Continuous v ∧ Phi k (liftField v) ∧ w ≤ v ∧
      (∀ y, v (inc R y) = p y) ∧ (∀ x ∉ R, v x = w x) ∧
      ν ≤ hessianMeasure k (liftField v) ∧
      hessianMeasure k (liftField v) R = hessianMeasure k (liftField p) univ := by
  have he := embedding ho R
  let d := fun y => p y - w (inc R y)
  let v := fun x => w x + Function.extend (inc R) d (fun _ => 0) x
  have hv : Continuous v := hw.add
    (extend_continuous he (hp.sub (hw.comp he.continuous)) ht)
  have hi (y) : v (inc R y) = p y := by
    simp only [v,he.injective.extend_apply,d]
    ring
  have hrange : range (inc R) = R := (range_inc R).trans hr.interior_eq
  have hout (x) (hx : x ∉ R) : v x = w x := by
    rw [← hrange] at hx
    simp only [v,Function.extend_apply' _ _ _ hx,add_zero]
  have hwv : w ≤ v := by
    intro x
    by_cases hx : x ∈ R
    · rw [← hrange] at hx
      obtain ⟨y,rfl⟩ := hx
      rw [hi]
      exact hle y
    exact (hout x hx).ge
  have hvk := patch_admissible ho hr hwk hpk hv hwv hi hout
  have hm := (hessian_graph hk hkn ho hvk).patch_eq ho R
    (hessian_graph hk hkn (Restriction.isOpen ho R) (admissible ho R hvk))
  have heq : liftField v ∘ inc R = liftField p := by
    funext y
    simp only [Function.comp_apply,liftField,hi]
  rw [heq] at hm
  have him : ν.restrict R ≤ (hessianMeasure k (liftField v)).restrict R := by
    have hl := Measure.map_mono (hpf.trans hm.le) he.measurableEmbedding.measurable
    rwa [he.measurableEmbedding.map_comap,he.measurableEmbedding.map_comap,hrange] at hl
  refine ⟨v,hv,hvk,hwv,hi,hout,?_,?_⟩
  · have C := (local_laws hk hkn ho).1.calculus ho
    exact glue hr.measurableSet (him.trans Measure.restrict_le_self)
      ((Measure.restrict_mono_measure hwf _).trans (contact_restrict C hr hwk hvk hwv hout))
  · rw [hm,he.measurableEmbedding.comap_apply,image_univ,hrange]

end RaisedPatch

end Hessian.Verified
