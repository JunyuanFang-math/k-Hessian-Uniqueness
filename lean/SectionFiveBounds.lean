import ExistenceResults

/-! Section 5.2. The concrete Hessian measure, the mass of a truncation,
and the two bounds for the limit in (5.16), for every 1 ≤ k ≤ n. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}
variable (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
include hk hkn ho

/-- Combine Lemma 5.1, the maximum principle and the quadratic capacity test. -/
theorem boundary_laws_all : BoundaryLaws k Ω (hessianMeasure k) := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  refine ⟨(Quadratic.tests ho.1 ho.2.2.2.1 hkn C).2, boundary_nonpositive hk hkn ho, ?_⟩
  intro w v hv hw hle hn
  exact lemma_5_1 hk hkn ho hv ((paperPhi_iff hk hkn ho.1).mpr hw) hle hn

/-- The limit in (5.4) of Remark 5.2. The barrier at index j uses the coefficient j+1. -/
theorem mass_recovery_5_3 {r : Ω → ℝ} (hr : ExhaustionFunction k r)
    (hu : BoundaryClass k (hessianMeasure k) u) :
    Tendsto (fun j => hessianMeasure k (u ⊔ barrier r j) univ)
      atTop (𝓝 (hessianMeasure k u univ)) := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let B := boundary_laws_all hk hkn ho
  have ha (j : ℕ) := hu.1.maximum (hr.phi C j)
  have hl := C.continuity ha hu.1 (hr.limit C hu.1 (B.sign hu))
  apply tendsto_of_le_liminf_of_limsup_le (hl.2 _ isOpen_univ)
  refine (limsup_le_iff).mpr fun a h => Eventually.of_forall fun j => ?_
  exact (B.upward hu (ha j) le_sup_left (sup_le (B.sign hu) (hr.nonpos j))).2.trans_lt h

/-- Truncating a solution from below preserves its total Hessian mass. -/
theorem truncation_mass (hu : BoundaryClass k (hessianMeasure k) u)
    {t : ℝ} (ht : 0 < t) :
    hessianMeasure k (cut u t) univ = hessianMeasure k u univ := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  exact cut_mass C (boundary_laws_all hk hkn ho) (Homogeneity.laws ho.1 C hk) ho hu ht

/-- The upper estimate is (5.9). For the lower estimate let ℓ tend to t from above. -/
theorem capacity_bounds (hu : BoundaryClass k (hessianMeasure k) u)
    {t : ℝ} (ht : 0 < t) :
    hessianMeasure k u (sublevel u t) ≤ scaledCap k (hessianMeasure k) u t ∧
    scaledCap k (hessianMeasure k) u t ≤ hessianMeasure k u univ := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let N := Homogeneity.laws ho.1 C hk
  refine ⟨scaledCap_lower C (boundary_laws_all hk hkn ho) N ho hu ht, ?_⟩
  have hzero : constantField Ω 0 = 0 := by funext; simp [constantField]
  have hh := N.constant 0
  rw [hzero] at hh
  have q := proposition_5_2 hk hkn ho ((paperPhi_iff hk hkn ho.1).mpr hh.1) le_rfl hu ht
  rw [hh.2, Measure.sub_zero] at q
  simpa [scaledCap, cap, gapSet, sublevel] using q

/-- Equation (5.16) for a strictly negative function. -/
theorem capacity_limit_of_negative (hu : BoundaryClass k (hessianMeasure k) u) (hs : ∀ x, u x < 0) :
    Tendsto (scaledCap k (hessianMeasure k) u) (𝓝[>] 0) (𝓝 (hessianMeasure k u univ)) := by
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
  have hl := tendsto_measure_iUnion_atTop (μ := hessianMeasure k u) hm
  rw [he] at hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨i, hi⟩ := (hl.eventually_const_lt ha).exists
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (stepSize_pos i))] with t ht ht'
    have hsub : A i ⊆ sublevel u t := fun _ hx =>
      lt_of_lt_of_le hx (EReal.coe_le_coe (neg_le_neg (le_of_lt ht')))
    exact hi.trans_le ((measure_mono hsub).trans (capacity_bounds hk hkn ho hu ht).1)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (capacity_bounds hk hkn ho hu ht).2.trans_lt ha

/-- The zero capacity of the pole set in (5.10) follows from (5.9). -/
theorem pole_capacity_zero (hu : BoundaryClass k (hessianMeasure k) u) :
    cap k (hessianMeasure k) (pole u) = 0 := by
  let _ := boundary_finite ((local_laws hk hkn ho.1).1.calculus ho.1) hu
  have bound (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal t ^ k * cap k (hessianMeasure k) (pole u) ≤ hessianMeasure k u univ := by
    refine le_trans ?_ (capacity_bounds hk hkn ho hu ht).2
    apply mul_le_mul_right
    apply capacity_mono
    intro x hx
    change u x = ⊥ at hx
    change u x < (↑(-t) : EReal)
    rw [hx]
    exact EReal.bot_lt_coe _
  by_contra hn
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (measure_ne_top (hessianMeasure k u) univ)
  have fin : cap k (hessianMeasure k) (pole u) ≠ ∞ := by
    have h := bound 1 one_pos
    simp at h
    exact ne_top_of_le_ne_top (measure_ne_top (hessianMeasure k u) univ) h
  have hpos := ENNReal.toReal_pos hn fin
  let t := 1 + ((m : ℝ) + 1) / (cap k (hessianMeasure k) (pole u)).toReal
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hineq := ENNReal.toReal_mono (measure_ne_top (hessianMeasure k u) univ) (bound t (by linarith))
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ t)] at hineq
  have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top (hessianMeasure k u) univ) (ENNReal.natCast_ne_top m)).mpr hm
  rw [ENNReal.toReal_natCast] at hlt
  have hpow : t ≤ t ^ k := by simpa using pow_le_pow_right₀ ht hk
  have hmul := (mul_le_mul_of_nonneg_right hpow hpos.le).trans hineq
  unfold t at hmul
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith

/-- Positive multiples preserve the boundary class in (1.4). -/
theorem boundary_scale (hu : BoundaryClass k (hessianMeasure k) u)
    {a : ℝ} (ha : 0 < a) :
    BoundaryClass k (hessianMeasure k) (fun x => (a : EReal) * u x) := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  obtain ⟨hp, f, hf, hl, d, hd, hfM⟩ := hu
  refine ⟨hp.positive_multiple ha, fun i x => (a : EReal) * f i x, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hphi, hz, b, hb⟩ := hf i
    refine ⟨hphi.positive_multiple ha, ?_, a*b, ?_⟩
    · have h := EReal.Tendsto.const_mul (a := (a : EReal)) hz
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
      rw [mul_zero] at h
      exact h
    · intro x
      rw [← mul_neg, EReal.coe_mul, EReal.coe_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (EReal.coe_nonneg.mpr ha.le),
        mul_le_mul_of_nonneg_left (hb x).2 (EReal.coe_nonneg.mpr ha.le)⟩
  · intro K hK
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal a) (hl K hK)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine h.congr (fun i => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [EReal.toReal_mul, EReal.toReal_coe, ← mul_sub, abs_mul,
      abs_of_nonneg ha.le, ENNReal.ofReal_mul ha.le]
  · refine ⟨(ENNReal.ofReal a ^ k) * d,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hd, ?_⟩
    intro i
    change hessianMeasure k (fun x => (a : EReal) * f i x) univ ≤ _
    rw [Homogeneity.scale ho.1 C (hf i).1 ha, smul_apply, smul_eq_mul]
    exact mul_le_mul_right (hfM i) _

end Hessian.Verified
