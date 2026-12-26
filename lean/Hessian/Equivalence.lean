import Hessian.Truncation
import Hessian.Existence

/-! Both directions of Proposition 5.4, relative to the same stated
background calculus and the construction at common poles. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
  {u : FieldOn Ω} {d s : Measure Ω}

theorem cut_mass (C : Calculus k Ω M) (B : BoundaryLaws k Ω M)
    (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω) (h : BoundaryClass k M u)
    {t : ℝ} (ht : 0 < t) : M (cut u t) univ = M u univ := by
  obtain ⟨_, _, _, _, r, hrc, hrp, hrn, hrt⟩ := hΩ
  have hr : ExhaustionFunction k r := ⟨hrc, hrp, hrn, hrt⟩
  apply le_antisymm (B.upward h (cut_phi N h.1 t) le_sup_left (cut_nonpos (B.sign h) ht)).2
  let w := fun i => u ⊔ barrier r i
  have hw (i : ℕ) : Phi k (w i) := h.1.maximum (hr.phi C i)
  apply (C.continuity hw h.1 (hr.limit C h.1 (B.sign h))).massBound
  intro i
  have hw0 : w i ≤ 0 := sup_le (B.sign h) (hr.nonpos i)
  have hc : cut u t ≤ cut (w i) t := sup_le_sup_right le_sup_left _
  have bound := (B.upward (cut_mem B N h ht) (cut_phi N (hw i) t) hc (cut_nonpos hw0 ht)).2
  have ht' : (↑(-t) : EReal) < 0 := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨K, hK, outside⟩ := mem_cocompact.mp
    (Tendsto.eventually_const_lt ht' (hr.bounds (B.sign h) i).1)
  have eqK : M (cut (w i) t) K = M (w i) K :=
    C.balance (cut_phi N (hw i) t) (hw i) K hK fun _ hx =>
      sup_eq_left.mpr (le_of_lt (outside hx))
  have eqout : M (cut (w i) t) Kᶜ = M (w i) Kᶜ :=
    C.localEq (hw i) (N.constant t).1 Kᶜ hK.measurableSet.compl outside
  rw [← measure_add_measure_compl (μ := M (w i)) hK.measurableSet,
    ← eqK, ← eqout, measure_add_measure_compl hK.measurableSet]
  exact bound

theorem diffuse_cut (C : Calculus k Ω M) (B : BoundaryLaws k Ω M)
    (N : Normalization k Ω M) (h : BoundaryClass k M u)
    (dec : Decomposes k M d s) (eqn : M u = d + s)
    {t : ℝ} (ht : 0 < t) : s (above u t) = 0 ∧
      M (cut u t) = d.restrict (above u t) + (M (cut u t)).restrict (level u t) ∧
      (M (cut u t)).restrict (level u t) (level u t)ᶜ = 0 := by
  have hm := h.1.upper.measurable
  have hA : MeasurableSet (above u t) := measurableSet_lt measurable_const hm
  have loc : (M (cut u t)).restrict (above u t) = (M u).restrict (above u t) := by
    apply Measure.ext
    intro E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    exact C.localEq h.1 (N.constant t).1 _ (hE.inter hA) inter_subset_right
  obtain ⟨S, hS, hs⟩ := dec.singular
  obtain ⟨z, hz, htest⟩ := cut_test N h.1 (B.sign h) ht
  have nullS : M (cut u t) S = 0 := by
    have null : M (liftField z) S ≤ cap k M S :=
      le_iSup (fun w : admissibleTests k Ω => M (liftField w.val) S) ⟨z, hz⟩
    rw [htest, smul_apply, nonpos_iff_eq_zero.mp (null.trans_eq hS), smul_zero]
  have null : s (above u t) = 0 := by
    have hle : s ≤ M u := eqn.symm ▸ Measure.le_add_left le_rfl
    have hn : s (S ∩ above u t) = 0 := by
      have hp := Measure.le_iff'.mp hle (S ∩ above u t)
      rw [← Measure.restrict_apply' (μ := M u) hA, ← loc] at hp
      exact nonpos_iff_eq_zero.mp (hp.trans ((Measure.le_iff'.mp
        Measure.restrict_le_self S).trans_eq nullS))
    apply measure_mono_null _ (measure_union_null hn hs)
    intro x hx
    by_cases hsx : x ∈ S
    · exact Or.inl ⟨hsx, hx⟩
    · exact Or.inr hsx
  refine ⟨null, split_level hm ?_ ?_⟩
  · rw [loc, eqn, Measure.restrict_add, Measure.restrict_eq_zero.mpr null, add_zero]
  · unfold cut
    rw [sup_comm]
    have below := C.localEq (N.constant t).1 h.1 _ (measurableSet_lt hm
      (measurable_const (a := (↑(-t) : EReal)))) Subset.rfl
    rw [(N.constant t).2, zero_apply] at below
    exact below

/-- The level sets in the equation refer to the canonical representative. -/
def Truncated (k : ℕ) (M : FieldOn Ω → Measure Ω) (u : FieldOn Ω) (d s : Measure Ω) : Prop :=
  ∃ layers : ℝ → Measure Ω,
    (∀ t : ℝ, 0 < t → BoundaryClass k M (cut u t) ∧
      IsFiniteMeasure (layers t) ∧ layers t (level u t)ᶜ = 0 ∧
      M (cut u t) = d.restrict (above u t) + layers t) ∧
    ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop → Narrow (layers ∘ t) s

theorem to_truncations (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    (hk : 1 ≤ k) (dec : Decomposes k M d s) (h : BoundaryClass k M u) (eqn : M u = d + s) :
    Truncated k M u d s ∧ (M u).restrict (pole u) = s := by
  let _ := boundary_finite C h
  let _ := isFiniteMeasure_of_le (M u) (show d ≤ M u from by rw [eqn]; exact Measure.le_add_right le_rfl)
  have hp := dec.diffuse _ (cap_pole C P B N hk h)
  have hm := h.1.upper.measurable
  let layers := fun t => (M (cut u t)).restrict (level u t)
  have e (t : ℝ) (ht : 0 < t) : M (cut u t) = d.restrict (above u t) + layers t :=
    (diffuse_cut C B N h dec eqn ht).2.1
  have hs : s (pole u)ᶜ = 0 := by
    rw [← exhaust_above]
    exact measure_iUnion_null fun i => (diffuse_cut C B N h dec eqn
      (by positivity : (0:ℝ) < i + 1)).1
  constructor
  · refine ⟨layers, ?_, ?_⟩
    · intro t ht
      let _ := boundary_finite C (cut_mem B N h ht)
      exact ⟨cut_mem B N h ht, isFiniteMeasure_of_le _ Measure.restrict_le_self,
        (diffuse_cut C B N h dec eqn ht).2.2, e t ht⟩
    · intro t ht hlim
      have weak := C.continuity (fun i => cut_phi N h.1 (t i)) h.1 (cut_L1 C h.1 ht hlim)
      rw [eqn] at weak
      refine ⟨(weak_split (s := s) (layers := layers ∘ t) hm hp hlim
        (fun i => e _ (ht i))).mp weak, ?_⟩
      have hh := (tail_zero hm hp hlim).const_add (s univ)
      rw [add_zero] at hh
      exact hh.congr' (Eventually.of_forall fun i =>
        (level_mass hm (e _ (ht i)) ((cut_mass C B N hΩ h (ht i)).trans
          (congrArg (fun ν : Measure Ω => ν univ) eqn))).symm)
  · rw [eqn, Measure.restrict_add, Measure.restrict_eq_zero.mpr hp, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)

theorem from_truncations (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    (hk : 1 ≤ k) [IsFiniteMeasure d] [IsFiniteMeasure s] (rad : Radon (d + s))
    (dec : Decomposes k M d s) (hu : Phi k u) (hu0 : u ≤ 0) (h : Truncated k M u d s) :
    BoundaryClass k M u ∧ M u = d + s := by
  obtain ⟨layers, eqn, narrow⟩ := h
  let a := fun i : ℕ => (i:ℝ) + 1
  have ha : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hap (i) : 0 < a i := by unfold a; positivity
  obtain ⟨D, hD⟩ := ENNReal.exists_nat_gt (measure_ne_top s univ)
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((narrow a hap ha).2.eventually_lt_const hD)
  let t := fun i : ℕ => a (i+r)
  have ht : Tendsto t atTop atTop :=
    ha.comp (tendsto_atTop_mono (fun i => Nat.le_add_right i r) tendsto_id)
  have tp (i) : 0 < t i := hap _
  have hl := cut_L1 C hu tp ht
  have eq (i) : M (cut u (t i)) = d.restrict (above u (t i)) + layers (t i) :=
    (eqn _ (tp i)).2.2.2
  have hb : MassBound (fun i => M (cut u (t i))) := by
    refine ⟨d univ + ↑D, (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.natCast_lt_top _⟩).ne, ?_⟩
    intro i
    change M (cut u (t i)) univ ≤ _
    rw [eq i, add_apply, Measure.restrict_apply_univ]
    exact add_le_add (measure_mono (subset_univ _)) (hr (i+r) (Nat.le_add_left r i)).le
  have mem := boundary_closed C B hΩ (fun i => (eqn _ (tp i)).1) hu hu0 hl hb
  have hp := dec.diffuse _ (cap_pole C P B N hk mem)
  have weak := (weak_split (s := s) (layers := layers ∘ t) hu.upper.measurable hp ht eq).mpr
    (narrow t tp ht).1
  let _ := hΩ.1.locallyCompactSpace
  exact ⟨mem, (C.continuity (fun i => cut_phi N hu (t i)) hu hl).unique
    weak (C.graph hu).radon rad⟩

theorem truncation_iff (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    (hk : 1 ≤ k) [IsFiniteMeasure d] [IsFiniteMeasure s] (rad : Radon (d + s))
    (dec : Decomposes k M d s) (hu : Phi k u) (hu0 : u ≤ 0) :
    (BoundaryClass k M u ∧ M u = d + s) ↔ Truncated k M u d s :=
  ⟨fun h => (to_truncations C P B N hΩ hk dec h.1 h.2).1,
    from_truncations C P B N hΩ hk rad dec hu hu0⟩

theorem unique_truncated (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    (hk : 1 ≤ k) [IsFiniteMeasure d] [IsFiniteMeasure s] (rad : Radon (d + s))
    (dec : Decomposes k M d s) {v : FieldOn Ω} (hu : Phi k u) (hv : Phi k v)
    (hu0 : u ≤ 0) (hv0 : v ≤ 0) (a : Truncated k M u d s) (b : Truncated k M v d s) :
    u = v := by
  obtain ⟨h, hu'⟩ := from_truncations C P B N hΩ hk rad dec hu hu0 a
  obtain ⟨g, hv'⟩ := from_truncations C P B N hΩ hk rad dec hv hv0 b
  exact unique_boundary C P B h g (hu'.trans hv'.symm)

end Hessian
