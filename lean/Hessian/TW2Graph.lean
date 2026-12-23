import Hessian.TW2Diagonal

/-! Weak continuity from the smooth approximation graph. This adapts the
diagonal argument in Trudinger and Wang, Hessian measures II, Section 5,
to the compact and open set inequalities in LocalWeak. No finiteness of the
mass on the full domain is required. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Hessian

variable {n k : ℕ} {Ω : Set (Point n)} {v : ℕ → FieldOn Ω} {u : FieldOn Ω}
    {ν : ℕ → Measure Ω} {μ : Measure Ω}

/-- Once the smooth approximation graph holds at every member of the
sequence and at its limit, local L¹ convergence implies local weak convergence. -/
theorem HasHessian.localWeak (hΩ : IsOpen Ω)
    (hv : ∀ i, HasHessian k (v i) (ν i)) (hu : HasHessian k u μ)
    (hl : LocalL1 (dx Ω) v u) : LocalWeak ν μ := by
  let _ := hΩ.locallyCompactSpace
  let _ := hu.radon.2.1
  let _ := hu.radon.2.2
  choose w hw using fun i => (hv i).approx
  let ρ := fun i j => smoothMeasure k Ω (w i j)
  have hwk (i) : LocalWeak (ρ i) (ν i) := (hv i).weak _ (hw i)
  have hm (i) : Measurable (v i) := (hv i).admissible.upper.measurable
  constructor
  · intro K hK
    rw [K.measure_eq_iInf_isOpen μ]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK hU hKU
    refine (limsup_le_iff).mpr fun a ha => ?_
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hp (i) : ∀ᶠ j in atTop, b < ν i K → b < ρ i j (interior L) := by
      by_cases h : b < ν i K
      · have h' := (le_liminf_iff).mp ((hwk i).2 _ isOpen_interior) b
          (h.trans_le (measure_mono hin))
        exact h'.mono fun _ hj _ => hj
      · exact Eventually.of_forall fun _ hi => (h hi).elim
    obtain ⟨s,hs,hsu⟩ := approximates_diagonal hΩ hm hl hw hp
    have hlim := (limsup_le_iff).mp ((hu.weak _ hsu).1 L hL) b
      (lt_of_le_of_lt (measure_mono hout) hb)
    filter_upwards [hlim] with i hi
    exact lt_of_le_of_lt (le_of_not_gt fun h =>
      hi.not_ge ((hs i h).le.trans (measure_mono interior_subset))) hba
  · intro U hU
    rw [hU.measurableSet.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
    obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK hU hKU
    refine (le_liminf_iff).mpr fun a ha => ?_
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hp (i) : ∀ᶠ j in atTop, ν i U < b → ρ i j L < b := by
      by_cases h : ν i U < b
      · have h' := (limsup_le_iff).mp ((hwk i).1 L hL) b
          (lt_of_le_of_lt (measure_mono hout) h)
        exact h'.mono fun _ hj _ => hj
      · exact Eventually.of_forall fun _ hi => (h hi).elim
    obtain ⟨s,hs,hsu⟩ := approximates_diagonal hΩ hm hl hw hp
    have hlim := (le_liminf_iff).mp ((hu.weak _ hsu).2 _ isOpen_interior) b
      (hb.trans_le (measure_mono hin))
    filter_upwards [hlim] with i hi
    exact lt_of_lt_of_le hab (le_of_not_gt fun h =>
      hi.not_ge ((measure_mono interior_subset).trans (hs i h).le))

end Hessian
