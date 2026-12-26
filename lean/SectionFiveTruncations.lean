import SectionFiveBounds
import SectionFiveNarrow
import SectionFiveParts

/-! Proposition 5.4 for the concrete Hessian measure. The arguments in
Hessian.Equivalence apply with the pole estimate (5.10) for all 1 ≤ k ≤ n.
We construct the decomposition and use bounded continuous test functions
for the convergence of the family of level measures. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {d s : Measure Ω}
variable (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
include hk hkn ho

/-- The solution determines the level measures in (5.12). Both identities
in (5.13) hold, the second for any measure satisfying the level equation. -/
private theorem truncations_of_solution [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k (hessianMeasure k) d s)
    (h : BoundaryClass k (hessianMeasure k) u) (eqn : hessianMeasure k u = d + s) :
    TruncatedTests k (hessianMeasure k) u d s ∧ s = (d + s).restrict (pole u) ∧
    ∀ t : ℝ, 0 < t → ∀ ω : Measure Ω,
      hessianMeasure k (cut u t) = d.restrict (above u t) + ω →
      ω univ = (d + s) {x | u x ≤ ↑(-t)} := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let B := boundary_laws_all hk hkn ho
  let N := Homogeneity.laws ho.1 C hk
  have hp := dec.diffuse _ (pole_capacity_zero hk hkn ho h)
  have hm := h.1.upper.measurable
  let layers := fun t => (hessianMeasure k (cut u t)).restrict (level u t)
  have e (t : ℝ) (ht : 0 < t) :
      hessianMeasure k (cut u t) = d.restrict (above u t) + layers t :=
    (diffuse_cut C B N h dec eqn ht).2.1
  have mass (t : ℝ) (ht : 0 < t) : hessianMeasure k (cut u t) univ = (d + s) univ :=
    (truncation_mass hk hkn ho h ht).trans (congrArg (fun ν : Measure Ω => ν univ) eqn)
  refine ⟨(truncated_iff_tests ho.1).mp ⟨layers, ?_, ?_⟩, ?_, ?_⟩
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
      (level_mass hm (e _ (ht i)) (mass _ (ht i))).symm)
  · have hs : s (pole u)ᶜ = 0 := by
      rw [← exhaust_above]
      exact measure_iUnion_null fun i => (diffuse_cut C B N h dec eqn
        (by positivity : (0:ℝ) < i + 1)).1
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hp, zero_add]
    exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)).symm
  · intro t ht ω hω
    have ha : MeasurableSet (above u t) := measurableSet_lt measurable_const hm
    have hs := measure_add_measure_compl (μ := s) ha
    rw [(diffuse_cut C B N h dec eqn ht).1, zero_add] at hs
    have hc : {x | u x ≤ ↑(-t)} = (above u t)ᶜ := by
      ext x
      change u x ≤ (↑(-t) : EReal) ↔ ¬(↑(-t) : EReal) < u x
      exact not_lt.symm
    rw [level_mass hm hω (mass t ht), hc, add_apply, hs, add_comm]

/-- Recover the boundary condition from uniform mass bounds on the integer
truncations, then use the vanishing capacity of the pole set. -/
private theorem solution_of_truncations [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k (hessianMeasure k) d s)
    (hu : Phi k u) (hu0 : u ≤ 0) (h : TruncatedTests k (hessianMeasure k) u d s) :
    BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = d + s := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let B := boundary_laws_all hk hkn ho
  let N := Homogeneity.laws ho.1 C hk
  obtain ⟨layers, eqn, narrow⟩ := (truncated_iff_tests ho.1).mpr h
  let a := fun i : ℕ => (i : ℝ) + 1
  have ha : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hap (i) : 0 < a i := by unfold a; positivity
  obtain ⟨D, hD⟩ := ENNReal.exists_nat_gt (measure_ne_top s univ)
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((narrow a hap ha).2.eventually_lt_const hD)
  let t := fun i : ℕ => a (i+r)
  have ht : Tendsto t atTop atTop :=
    ha.comp (tendsto_atTop_mono (fun i => Nat.le_add_right i r) tendsto_id)
  have tp (i) : 0 < t i := hap _
  have hl := cut_L1 C hu tp ht
  have eq (i) : hessianMeasure k (cut u (t i)) = d.restrict (above u (t i)) + layers (t i) :=
    (eqn _ (tp i)).2.2.2
  have hb : MassBound (fun i => hessianMeasure k (cut u (t i))) := by
    refine ⟨d univ + ↑D, (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.natCast_lt_top _⟩).ne, ?_⟩
    intro i
    change hessianMeasure k (cut u (t i)) univ ≤ _
    rw [eq i, add_apply, Measure.restrict_apply_univ]
    exact add_le_add (measure_mono (subset_univ _)) (hr (i+r) (Nat.le_add_left r i)).le
  have mem := boundary_closed C B ho (fun i => (eqn _ (tp i)).1) hu hu0 hl hb
  have hp := dec.diffuse _ (pole_capacity_zero hk hkn ho mem)
  have weak := (weak_split (s := s) (layers := layers ∘ t) hu.upper.measurable hp ht eq).mpr
    (narrow t tp ht).1
  let _ := ho.1.locallyCompactSpace
  have rad : Radon (d + s) := ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨mem, (C.continuity (fun i => cut_phi N hu (t i)) hu hl).unique
    weak (C.graph hu).radon rad⟩

/-- Proposition 5.4. The pair d,s is the unique decomposition (5.11) of μ.
The two conditions are equivalent, and either implies both identities (5.13). -/
theorem proposition_5_3 (hu : PaperPhi k u) (hu0 : u ≤ 0)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ d s : Measure Ω, μ = d + s ∧ BorelDecomposes k (hessianMeasure k) d s ∧
      (∀ d' s', μ = d' + s' → BorelDecomposes k (hessianMeasure k) d' s' → d = d' ∧ s = s') ∧
      ((BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ) ↔
        TruncatedTests k (hessianMeasure k) u d s) ∧
      ((BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ) ∨
        TruncatedTests k (hessianMeasure k) u d s →
        s = μ.restrict (pole u) ∧ ∀ t : ℝ, 0 < t → ∀ ω : Measure Ω,
          hessianMeasure k (cut u t) = d.restrict (above u t) + ω →
          ω univ = μ {x | u x ≤ ↑(-t)}) := by
  obtain ⟨d, s, hd, hdec⟩ := parts_exists k (hessianMeasure k) μ
  refine ⟨d, s, hd, hdec, fun _ _ he h => parts_unique hdec h (hd.symm.trans he), ?_⟩
  let _ := isFiniteMeasure_of_le μ (show d ≤ μ from hd.symm ▸ Measure.le_add_right le_rfl)
  let _ := isFiniteMeasure_of_le μ (show s ≤ μ from hd.symm ▸ Measure.le_add_left le_rfl)
  have dec := hdec.toDecomposes hk hkn ho (fun h => pole_capacity_zero hk hkn ho h)
  have back := solution_of_truncations hk hkn ho dec ((paperPhi_iff hk hkn ho.1).mp hu) hu0
  rw [hd]
  refine ⟨⟨fun h => (truncations_of_solution hk hkn ho dec h.1 h.2).1, back⟩, ?_⟩
  intro h
  obtain ⟨hm, he⟩ := h.elim id back
  exact (truncations_of_solution hk hkn ho dec hm he).2

end Hessian.Verified
