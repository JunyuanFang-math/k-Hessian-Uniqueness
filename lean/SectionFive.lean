import Hessian

/-! Applications of the complete maximum inequality to (1.3).
This file uses the constructed Hessian measure for all 1 ≤ k ≤ n.
The order of the total masses and the capacity inequality are both
specialized to the manuscript's class. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

/-- Lemma 5.1, including membership of the larger function. -/
theorem lemma_5_1 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : PaperPhi k v)
    (huv : u ≤ v) (hv0 : v ≤ 0) :
    BoundaryClass k (hessianMeasure k) v ∧
      hessianMeasure k v univ ≤ hessianMeasure k u univ := by
  obtain ⟨L,W⟩ := local_laws hk hkn ho.1
  exact Boundary.order (L.calculus ho.1) ho hk W hu ((paperPhi_iff hk hkn ho.1).mp hv) huv hv0

/-- Apply Corollary 1.2 to the approximants in (1.3), then pass to
the limit by local L¹ convergence and pointwise recovery. -/
theorem boundary_nonpositive (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) : u ≤ 0 := by
  let _ := ho.1.locallyCompactSpace
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have hp := paperPhi_iff hk hkn ho.1 (u := (0 : FieldOn Ω))
  obtain ⟨ha,f,hf,hl,_⟩ := hu
  have h0 : Phi k (0 : FieldOn Ω) ∧ hessianMeasure k (0 : FieldOn Ω) = 0 := by
    have hz := (Homogeneity.laws ho.1 C hk).constant 0
    have hz' : constantField Ω 0 = 0 := by ext x; simp [constantField]
    rw [hz'] at hz
    exact hz
  have hnf (i : ℕ) : f i ≤ 0 :=
    corollary_1_2 hk hkn ho.1 ho.2.2.2.1 ((paperPhi_iff hk hkn ho.1).mpr (hf i).1)
      (hp.mpr h0.1) (by rw [h0.2]; exact bot_le)
      (zeroTrace_collar (hf i).2.1 (tendsto_const_nhds (x := (0:EReal))))
  apply C.reps ha h0.1
  obtain ⟨K,hK,hcov⟩ := isSigmaCompact_univ (X := Ω)
  rw [← Measure.restrict_univ (μ := dx Ω),← hcov,ae_restrict_iUnion_iff]
  intro j
  have h : (∫⁻ x in K j, ENNReal.ofReal (u x).toReal ∂dx Ω) ≤ 0 := by
    apply ge_of_tendsto (hl _ (hK j))
    refine Eventually.of_forall fun i => lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
    have hle := EReal.toReal_nonpos (hnf i x)
    linarith [neg_le_abs ((f i x).toReal - (u x).toReal)]
  have he := (lintegral_eq_zero_iff ha.upper.measurable.ereal_toReal.ennreal_ofReal).mp
    (nonpos_iff_eq_zero.mp h)
  filter_upwards [he,ae_restrict_of_ae (C.graph ha).finiteAE] with x hx hfin
  exact (EReal.coe_toReal (ha.noTop x) hfin).symm.le.trans
    (EReal.coe_nonpos.mpr (ENNReal.ofReal_eq_zero.mp hx))

/-- Proposition 5.2, estimate (5.5). Measure subtraction denotes the
positive part. Only the measure of v needs to be finite. -/
theorem proposition_5_2 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : PaperPhi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k (hessianMeasure k) v)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ k * cap k (hessianMeasure k) (gapSet u v t) ≤
      (hessianMeasure k v - hessianMeasure k u) univ := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have h := (paperPhi_iff hk hkn ho.1).mp hu
  have hv0 := boundary_nonpositive hk hkn ho hv
  let _ := boundary_finite C hv
  let ν := hessianMeasure k v ⊓ hessianMeasure k u
  have hν : ν ≤ hessianMeasure k v := inf_le_left
  have hνu : ν ≤ hessianMeasure k u := inf_le_right
  let _ := isFiniteMeasure_of_le (hessianMeasure k v) hν
  let E := gapSet u v t
  have hE : MeasurableSet E := measurableSet_lt hv.1.upper.measurable
    (h.upper.measurable.add measurable_const)
  unfold cap capacity
  rw [ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨z,hz⟩
  obtain ⟨ha,lower⟩ := C.addTest h hz.1 t ht
  have hmax := theorem_1_1 hk hkn ho.1 ((paperPhi_iff hk hkn ho.1).mpr ha)
    ((paperPhi_iff hk hkn ho.1).mpr hv.1)
    (hνu.trans ((Measure.le_add_right le_rfl).trans lower)) hν
  have sub : E ⊆ {x | v x < perturb u t z x} := by
    intro x hx
    have hs : -t ≤ t * z x := by nlinarith [(hz.2 x).1]
    exact lt_of_lt_of_le (show v x < u x + ↑(-t) from hx)
      (add_le_add_right (EReal.coe_le_coe hs) _)
  have extra : ν E + ENNReal.ofReal t ^ k * hessianMeasure k (liftField z) E ≤
      hessianMeasure k (perturb u t z ⊔ v) E := by
    rw [C.localEq ha hv.1 E hE sub]
    exact (add_le_add_left (Measure.le_iff'.mp hνu E) _).trans (Measure.le_iff'.mp lower E)
  have hw : perturb u t z ≤ 0 := by
    intro x
    have htz := mul_nonpos_of_nonneg_of_nonpos ht.le (hz.2 x).2
    exact (add_le_add (hu0 x) (EReal.coe_nonpos.mpr htz)).trans_eq (add_zero _)
  have order := (lemma_5_1 hk hkn ho hv ((paperPhi_iff hk hkn ho.1).mpr
    (ha.maximum hv.1)) le_sup_right (sup_le hw hv0)).2
  have total := (gain_on_subset hmax hE (subset_univ E) extra).trans order
  exact (ENNReal.le_sub_of_add_le_left (measure_ne_top ν univ) total).trans
    (mass_defect (hessianMeasure k v) (hessianMeasure k u))

/-- The last assertion of Proposition 5.2 follows from (5.5). -/
theorem comparison_5_2 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : PaperPhi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k (hessianMeasure k) v)
    (order : hessianMeasure k v ≤ hessianMeasure k u) : u ≤ v := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have h := (paperPhi_iff hk hkn ho.1).mp hu
  obtain ⟨z,hz,c,hc,hvol⟩ := (Quadratic.tests ho.1 ho.2.2.2.1 hkn C).2
  have null (i : ℕ) : dx Ω (gapSet u v (stepSize i)) = 0 := by
    have q := proposition_5_2 hk hkn ho hu hu0 hv (stepSize_pos i)
    rw [Measure.sub_eq_zero_of_le order, zero_apply] at q
    have cz := eq_zero_of_ne_zero_of_mul_left_eq_zero
      (pow_ne_zero k (ENNReal.ofReal_pos.mpr (stepSize_pos i)).ne') (nonpos_iff_eq_zero.mp q)
    have bound := (Measure.le_iff'.mp hvol _).trans
      (le_iSup (fun w : admissibleTests k Ω =>
        hessianMeasure k (liftField w.val) (gapSet u v (stepSize i))) ⟨z,hz⟩)
    change c * dx Ω _ ≤ cap k (hessianMeasure k) _ at bound
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero hc (nonpos_iff_eq_zero.mp (bound.trans_eq cz))
  apply C.reps h hv.1
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null null)
  intro x hx
  exact mem_iUnion.mpr (shift_exists (h.noTop x) (lt_of_not_ge hx))

/-- Theorem 1.3, uniqueness by two applications of Proposition 5.2. -/
theorem unique_via_capacity (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : BoundaryClass k (hessianMeasure k) v)
    (he : hessianMeasure k u = hessianMeasure k v) : u = v :=
  le_antisymm
    (comparison_5_2 hk hkn ho ((paperPhi_iff hk hkn ho.1).mpr hu.1)
      (boundary_nonpositive hk hkn ho hu) hv he.ge)
    (comparison_5_2 hk hkn ho ((paperPhi_iff hk hkn ho.1).mpr hv.1)
      (boundary_nonpositive hk hkn ho hv) hu he.le)

end Hessian.Verified
