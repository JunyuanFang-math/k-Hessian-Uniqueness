import Hessian.Equivalence

/-! The quantitative estimates and limit in Corollary 5.5. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
  {u : FieldOn Ω}

def sublevel (u : FieldOn Ω) (t : ℝ) : Set Ω := {x | u x < ↑(-t)}

def scaledCap (k : ℕ) (M : FieldOn Ω → Measure Ω) (u : FieldOn Ω) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t ^ k * cap k M (sublevel u t)

theorem scaledCap_upper (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M)
    (hu : BoundaryClass k M u) {t : ℝ} (ht : 0 < t) :
    scaledCap k M u t ≤ M u univ := by
  let _ := boundary_finite C hu
  have hzero : constantField Ω 0 = 0 := by funext; simp [constantField]
  have hh := N.constant 0
  rw [hzero] at hh
  have q := quantitative_comparison (testInputs C P B hh.1 le_rfl hu) ht
  rw [hh.2, Measure.sub_zero] at q
  simpa [scaledCap, cap, gapSet, sublevel] using q

theorem cut_complement_mass (C : Calculus k Ω M) (B : BoundaryLaws k Ω M)
    (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω) (hu : BoundaryClass k M u)
    {s : ℝ} (hs : 0 < s) : M u (above u s)ᶜ = M (cut u s) (above u s)ᶜ := by
  let _ := boundary_finite C hu
  have hA : MeasurableSet (above u s) := measurableSet_lt measurable_const hu.1.upper.measurable
  have eq : M (cut u s) (above u s) = M u (above u s) :=
    C.localEq hu.1 (N.constant s).1 _ hA Subset.rfl
  apply (ENNReal.add_right_inj (measure_ne_top (M u) (above u s))).mp
  rw [measure_add_measure_compl hA, ← eq, measure_add_measure_compl hA,
    cut_mass C B N hΩ hu hs]

theorem scaledCap_lower (C : Calculus k Ω M) (B : BoundaryLaws k Ω M)
    (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω) (hu : BoundaryClass k M u)
    {t : ℝ} (ht : 0 < t) : M u (sublevel u t) ≤ scaledCap k M u t := by
  let s := fun i => t + stepSize i
  let A := fun i => (above u (s i))ᶜ
  have ha : Monotone A := by
    intro i j hij x hx
    exact not_lt.mpr ((le_of_not_gt hx).trans (EReal.coe_le_coe
      (neg_le_neg (add_le_add_right (stepSize_anti hij) t))))
  have hlim : Tendsto s atTop (𝓝 t) := by
    have h : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h.const_add t
  have hsub (i : ℕ) : A i ⊆ sublevel u t := by
    intro x hx
    exact (le_of_not_gt hx).trans_lt (EReal.coe_lt_coe_iff.mpr
      (neg_lt_neg (lt_add_of_pos_right t (stepSize_pos i))))
  have hUnion : (⋃ i, A i) = sublevel u t := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    have ha' := EReal.tendsto_coe.mpr hlim.neg
    obtain ⟨i, hi⟩ := (ha'.eventually_const_lt (show u x < ↑(-t) from hx)).exists
    exact mem_iUnion.mpr ⟨i, hi.not_gt⟩
  have hM := tendsto_measure_iUnion_atTop (μ := M u) ha
  rw [hUnion] at hM
  apply le_of_tendsto_of_tendsto' hM (ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.pow (n := k) (ENNReal.tendsto_ofReal hlim))
    (Or.inl (pow_ne_zero k (ENNReal.ofReal_pos.mpr ht).ne')))
  intro i
  have hs : 0 < s i := ht.trans (lt_add_of_pos_right _ (stepSize_pos i))
  obtain ⟨z, hz, he⟩ := cut_test N hu.1 (B.sign hu) hs
  change M u (above u (s i))ᶜ ≤ _
  rw [cut_complement_mass C B N hΩ hu hs, he, smul_apply, smul_eq_mul]
  exact mul_le_mul_right ((measure_mono (hsub i)).trans
    (le_iSup (fun w : admissibleTests k Ω => M (liftField w.val) (sublevel u t)) ⟨z, hz⟩)) _


theorem scaledCap_limit (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    (hu : BoundaryClass k M u) (hs : ∀ x, u x < 0) :
    Tendsto (scaledCap k M u) (𝓝[>] 0) (𝓝 (M u univ)) := by
  let A := fun i => sublevel u (stepSize i)
  have hm : Monotone A := fun _ _ hij _ hx =>
    lt_of_lt_of_le hx (EReal.coe_le_coe (neg_le_neg (stepSize_anti hij)))
  have h : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : Tendsto (fun i => (↑(-stepSize i) : EReal)) atTop (𝓝 0) := by
    simpa only [neg_zero, EReal.coe_zero] using EReal.tendsto_coe.mpr h.neg
  have he : (⋃ i, A i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := (h0.eventually_const_lt (hs x)).exists
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hl := tendsto_measure_iUnion_atTop (μ := M u) hm
  rw [he] at hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨i, hi⟩ := (hl.eventually_const_lt ha).exists
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (stepSize_pos i))] with t ht ht'
    have hsub : A i ⊆ sublevel u t := fun _ hx =>
      lt_of_lt_of_le hx (EReal.coe_le_coe (neg_le_neg (le_of_lt ht')))
    exact hi.trans_le ((measure_mono hsub).trans (scaledCap_lower C B N hΩ hu ht))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (scaledCap_upper C P B N hu ht).trans_lt ha


/-- Converse under the additional input of a continuous negative
exhaustion of finite mass. This gives a convenient special case of the
auxiliary functions used in Corollary 5.5. -/
theorem boundary_of_scaledCap (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M) (hΩ : Hyperconvex k Ω)
    {r : Ω → ℝ} (hr : ExhaustionFunction k r) (hf : IsFiniteMeasure (M (liftField r)))
    (hu : Phi k u) (hs : ∀ x, u x < 0)
    (h : liminf (scaledCap k M u) (𝓝[>] 0) < ∞) : BoundaryClass k M u := by
  have hu0 : u ≤ 0 := fun x => (hs x).le
  refine boundary_of_barriers C hr hu hu0 ⟨_, h.ne, ?_⟩
  intro j
  have hb : BoundaryClass k M (barrier r j) := by
    have hn := hr.nonpos j
    have ht : barrier r j ⊔ barrier r j = barrier r j := sup_idem _
    have hbd := hr.bounds hn j
    rw [ht] at hbd
    refine ⟨hr.phi C j, fun _ => barrier r j, fun _ => ⟨hr.phi C j, hbd⟩, ?_,
      M (barrier r j) univ, ?_, fun _ => le_rfl⟩
    · intro K _
      simp
    · have he : barrier r j = fun x => (↑(j+1:ℝ) : EReal) * liftField r x := by
        funext x
        exact EReal.coe_mul _ _
      rw [he, (N.scale hr.admissible _ (show (0:ℝ) < j+1 by positivity)).2,
        smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
  have hw := (B.upward hb (hu.maximum hb.1) le_sup_right (sup_le hu0 (B.sign hb))).1
  have hwneg (x : Ω) : (u ⊔ barrier r j) x < 0 := by
    apply max_lt (hs x)
    change (↑((j+1:ℝ) * r x) : EReal) < 0
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact mul_neg_of_pos_of_neg (by positivity) (hr.negative x)
  rw [← (scaledCap_limit C P B N hΩ hw hwneg).liminf_eq]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun t => mul_le_mul_right
    (capacity_mono (fun x hx => lt_of_le_of_lt (le_sup_left : u x ≤ (u ⊔ barrier r j) x) hx)) _

end Hessian
