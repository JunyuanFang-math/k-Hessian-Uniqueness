import Stability
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)}
namespace FixedDomain
theorem volume_finite (ho : Hyperconvex k Ω) : IsFiniteMeasure (dx Ω) :=
  stability_volume_finite ho

/-- A local identity passes to a weak limit on the same open patch. -/
theorem identify {μ ν : Measure Ω} {a : ℕ → Measure Ω} (hμ : Radon μ) (hν : Radon ν)
    (h : LocalWeak a μ) {R : Set Ω} (hr : IsOpen R)
    (he : ∀ i, (a i).restrict R = ν.restrict R) :
    μ.restrict R = ν.restrict R := by
  let _ := hμ.2.1
  let _ := hν.2.1
  let _ := hν.2.2
  have e (S : Set Ω) (hs : S ⊆ R) (i : ℕ) : a i S = ν S := by
    rw [← Measure.restrict_eq_self (a i) hs, he, Measure.restrict_eq_self _ hs]
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  have hm := hS.inter hr.measurableSet
  apply le_antisymm
  · rw [(S ∩ R).measure_eq_iInf_isOpen ν]
    refine le_iInf fun U => le_iInf fun hU => le_iInf fun hu => ?_
    have hb := h.2 _ (hu.inter hr)
    simp_rw [e (U ∩ R) inter_subset_right,liminf_const] at hb
    exact (measure_mono (subset_inter hU inter_subset_right)).trans
      (hb.trans (measure_mono inter_subset_left))
  · rw [hm.measure_eq_iSup_isCompact ν]
    refine iSup_le fun K => iSup_le fun hs => iSup_le fun hc => ?_
    have hb := h.1 K hc
    simp_rw [e K (hs.trans inter_subset_right),limsup_const] at hb
    exact hb.trans (measure_mono hs)

theorem cover_eq {μ ν : Measure Ω} (h : ∀ x : Ω, ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧
    μ.restrict R = ν.restrict R) : μ = ν := by
  choose R hx ho he using h
  obtain ⟨S,hS,hU⟩ := TopologicalSpace.isOpen_iUnion_countable R ho
  have hcov : ⋃ i : S, R i.val = univ := by
    rw [iUnion_subtype,hU]
    exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hx x⟩
  let _ := hS.to_subtype
  simpa only [hcov,Measure.restrict_univ] using
    (Measure.restrict_iUnion_congr (μ := μ) (ν := ν) (s := fun i : S => R i.val)).mpr
      (fun i => he i.val)

end FixedDomain
end Hessian.Verified
