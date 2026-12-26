import ExistenceResults

/-! The decomposition (5.11) into diffuse and singular parts. A countable
union of Borel sets of zero capacity attains the supremum of their masses. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
  {d s d' s' : Measure Ω}

/-- The two conditions on Borel sets in (5.11). -/
structure BorelDecomposes (k : ℕ) (M : FieldOn Ω → Measure Ω) (d s : Measure Ω) : Prop where
  diffuse : ∀ E, MeasurableSet E → cap k M E = 0 → d E = 0
  singular : ∃ S, MeasurableSet S ∧ cap k M S = 0 ∧ s Sᶜ = 0

private theorem cap_zero_iff_tests {E : Set Ω} :
    cap k M E = 0 ↔ ∀ z : admissibleTests k Ω, M (liftField z.val) E = 0 := by
  unfold cap capacity
  constructor
  · intro h z
    exact bot_unique ((le_iSup (fun w : admissibleTests k Ω => M (liftField w.val) E) z).trans_eq h)
  · intro h
    exact bot_unique (iSup_le fun z => (h z).le)

private theorem union_cap_zero {E F : Set Ω} (he : cap k M E = 0) (hf : cap k M F = 0) :
    cap k M (E ∪ F) = 0 :=
  cap_zero_iff_tests.mpr fun z =>
    measure_union_null (cap_zero_iff_tests.mp he z) (cap_zero_iff_tests.mp hf z)

/-- Existence of the two parts for any finite datum. -/
theorem parts_exists (k : ℕ) (M : FieldOn Ω → Measure Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ d s, μ = d + s ∧ BorelDecomposes k M d s := by
  let A : Set ℝ≥0∞ := {r | ∃ S : Set Ω, MeasurableSet S ∧ cap k M S = 0 ∧ μ S = r}
  have ha : A.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, cap_zero_iff_tests.mpr (fun _ => measure_empty), measure_empty⟩
  obtain ⟨r, -, hr, h⟩ := exists_seq_tendsto_sSup ha ⟨⊤, fun _ _ => le_top⟩
  choose E hE hc hm using h
  let S := ⋃ i, E i
  have hS : MeasurableSet S := MeasurableSet.iUnion hE
  have hz : cap k M S = 0 :=
    cap_zero_iff_tests.mpr fun z => measure_iUnion_null fun i => cap_zero_iff_tests.mp (hc i) z
  have hmax : sSup A ≤ μ S := by
    apply le_of_tendsto hr
    exact Eventually.of_forall fun i => (hm i).symm.trans_le (measure_mono (subset_iUnion E i))
  refine ⟨μ.restrict Sᶜ, μ.restrict S, (Measure.restrict_compl_add_restrict hS).symm, ?_, ?_⟩
  · intro F hF hf
    have hle : μ (S ∪ F) ≤ μ S :=
      (le_sSup (s := A) ⟨S ∪ F, hS.union hF, union_cap_zero hz hf, rfl⟩).trans hmax
    rw [Measure.restrict_apply hF, ← sdiff_eq, ← union_sdiff_left,
      measure_sdiff subset_union_left hS.nullMeasurableSet (measure_ne_top μ S)]
    exact tsub_eq_zero_of_le hle
  · refine ⟨S, hS, hz, ?_⟩
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]

private theorem parts_restrict {S : Set Ω} (h : BorelDecomposes k M d s)
    (hs : MeasurableSet S) (hz : cap k M S = 0) (hc : s Sᶜ = 0) :
    (d + s).restrict Sᶜ = d ∧ (d + s).restrict S = s := by
  have hd := h.diffuse S hs hz
  have hd' : d.restrict Sᶜ = d :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hd))
  have hs' : s.restrict S = s := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)
  rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_eq_zero.mpr hd,
    Measure.restrict_eq_zero.mpr hc, hd', hs', add_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- The union of the two exceptional sets determines both decompositions. -/
theorem parts_unique (h : BorelDecomposes k M d s) (h' : BorelDecomposes k M d' s')
    (he : d + s = d' + s') : d = d' ∧ s = s' := by
  obtain ⟨S, hS, hz, hs⟩ := h.singular
  obtain ⟨T, hT, hz', ht⟩ := h'.singular
  have hu := hS.union hT
  have hv := union_cap_zero hz hz'
  have a := parts_restrict h hu hv (measure_mono_null (compl_subset_compl.mpr subset_union_left) hs)
  have b := parts_restrict h' hu hv (measure_mono_null (compl_subset_compl.mpr subset_union_right) ht)
  rw [he] at a
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-- The auxiliary truncation lemmas use diffuseness on arbitrary sets.
Solve for the diffuse part by Theorem 1.4(ii). The pole set is Borel and
has zero capacity by (5.10). Elsewhere the Hessian measures of the bounded
truncations control even the outer measure of a set of zero capacity. -/
theorem BorelDecomposes.toDecomposes [IsFiniteMeasure d]
    (h : BorelDecomposes k (hessianMeasure k) d s)
    (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hp : ∀ {u : FieldOn Ω}, BoundaryClass k (hessianMeasure k) u →
      cap k (hessianMeasure k) (pole u) = 0) : Decomposes k (hessianMeasure k) d s := by
  obtain ⟨S, -, hS, hs⟩ := h.singular
  refine ⟨?_, S, hS, hs⟩
  obtain ⟨u, ⟨hu, he⟩, -⟩ := theorem_1_3_ii hk hkn ho d
  have hm := hu.1.upper.measurable
  have hz := h.diffuse (pole u) (measurableSet_eq_fun hm measurable_const) (hp hu)
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let N := Homogeneity.laws ho.1 C hk
  intro E hc
  rw [← measure_sdiff_null (s := E) hz, sdiff_eq, ← exhaust_above, inter_iUnion]
  apply measure_iUnion_null
  intro i
  let t := (i : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have ha : MeasurableSet (above u t) := measurableSet_lt measurable_const hm
  have loc : (hessianMeasure k (cut u t)).restrict (above u t) = d.restrict (above u t) := by
    rw [← he]
    apply Measure.ext
    intro F hF
    rw [Measure.restrict_apply hF, Measure.restrict_apply hF]
    exact C.localEq hu.1 (N.constant t).1 _ (hF.inter ha) inter_subset_right
  obtain ⟨z, hzt, heq⟩ := cut_test N hu.1 (boundary_nonpositive hk hkn ho hu) ht
  have hnull : hessianMeasure k (cut u t) E = 0 := by
    rw [heq, smul_apply, cap_zero_iff_tests.mp hc ⟨z, hzt⟩, smul_zero]
  change d (E ∩ above u t) = 0
  rw [← Measure.restrict_apply' ha, ← loc, Measure.restrict_apply' ha]
  exact measure_mono_null inter_subset_left hnull

end Hessian.Verified
