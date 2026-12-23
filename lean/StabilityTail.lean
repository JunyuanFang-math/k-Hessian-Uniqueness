import SectionFive

/-! Uniform integrability in Theorem 1.3 for k ≥ 2. The capacity
comparison with zero and one fixed quadratic test suffice. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace Hessian.Verified

section Dyadic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : ℕ} {M a : ℝ} {f : X → ℝ}

/-- The integral of a nonnegative function on each dyadic layer is
controlled by its value at the upper endpoint times the volume of the
superlevel set at the lower endpoint. No a priori integrability is needed. -/
theorem dyadic_tail_integral (hk : 2 ≤ k) (hf : Measurable f)
    (hM : 0 ≤ M) (hd : ∀ t : ℝ, 0 < t → t^k * μ.real {x | t < f x} ≤ M)
    (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (a * μ.real univ + 4*M / a^(k-1)) := by
  let t (i : ℕ) := 2^i * a
  have ht (i : ℕ) : 0 < t i := by unfold t; positivity
  let S (i : ℕ) := {x | t i < f x}
  have hs (i) : MeasurableSet (S i) := measurableSet_lt measurable_const hf
  let g (i : ℕ) := (S i).indicator (fun _ => ENNReal.ofReal (2*t i))
  have hg (i) : Measurable (g i) := measurable_const.indicator (hs i)
  have hpoint (x) : ENNReal.ofReal (f x) ≤ ENNReal.ofReal a + ∑' i, g i x := by
    have hex : ∃ i, f x ≤ t i := by
      obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (f x/a) (by norm_num : (1:ℝ) < 2)
      exact ⟨i, ((div_lt_iff₀ ha).mp hi).le⟩
    have hmax := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he,show t 0 = a by simp [t]] at hmax
      exact (ENNReal.ofReal_le_ofReal hmax).trans (le_add_of_nonneg_right zero_le)
    | succ i =>
      have hx : x ∈ S i := lt_of_not_ge (Nat.find_min hex (by omega : i < Nat.find hex))
      rw [he,show t (i+1) = 2*t i by simp only [t,pow_succ',mul_assoc]] at hmax
      apply le_add_left
      apply le_trans _ (le_tsum (fun i => g i x) i)
      rw [show g i x = _ from indicator_of_mem hx _]
      exact ENNReal.ofReal_le_ofReal hmax
  let C := 2*M / a^(k-1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hterm (i : ℕ) : (∫⁻ x, g i x ∂μ) ≤ ENNReal.ofReal (C * (2⁻¹ : ℝ)^i) := by
    have h₁ : 2*t i * μ.real (S i) ≤ 2*M / (t i)^(k-1) := by
      apply (le_div_iff₀ (pow_pos (ht i) _)).mpr
      rw [mul_assoc 2, mul_assoc 2, mul_right_comm (t i), ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact mul_le_mul_of_nonneg_left (hd _ (ht i)) (by norm_num)
    have h₂ : (2:ℝ)^i * a^(k-1) ≤ (t i)^(k-1) := by
      unfold t
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)) (by positivity)
    unfold g
    rw [lintegral_indicator (hs i),setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ (S i)),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (ht i).le)]
    apply ENNReal.ofReal_le_ofReal
    refine h₁.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h₂).trans_eq ?_)
    unfold C
    rw [inv_pow, ← div_eq_mul_inv, div_div, mul_comm ((2:ℝ)^i)]
  apply le_trans (lintegral_mono hpoint)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum (fun i =>
    (hg i).aemeasurable), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha.le, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  apply add_le_add le_rfl
  refine (tsum_le_tsum hterm).trans_eq ?_
  have hsum := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq]
  unfold C
  congr 1
  ring

end Dyadic

variable {n k : ℕ} {Ω : Set (Point n)}

theorem stability_volume_finite (ho : Hyperconvex k Ω) : IsFiniteMeasure (dx Ω) := by
  constructor
  have h := (measurePreserving_subtype_coe (μa := volume) ho.1.measurableSet).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,Measure.restrict_apply_univ] at h
  exact h.trans_lt ho.2.2.2.1.measure_lt_top

/-- A fixed quadratic test in (5.5) turns the mass bound into a
distribution estimate, valid also at k = 1. -/
theorem stability_distribution (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    {d : ℝ≥0∞} (hd : d ≠ ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, BoundaryClass k (hessianMeasure k) v →
      hessianMeasure k v univ ≤ d → ∀ t : ℝ, 0 < t →
      t^k * (dx Ω).real {x | t < |(v x).toReal|} ≤ M := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  obtain ⟨z,hz,c,hc,hvol⟩ := (Quadratic.tests ho.1 ho.2.2.2.1 hkn C).2
  refine ⟨(d/c).toReal,ENNReal.toReal_nonneg,?_⟩
  intro v hv hm t ht
  have hv0 := boundary_nonpositive hk hkn ho hv
  have hzero : PaperPhi k (0 : FieldOn Ω) :=
    (paperPhi_iff hk hkn ho.1).mpr (Locality.zero_admissible ho.1)
  have hcap := (proposition_5_2 hk hkn ho hzero le_rfl hv ht).trans
    ((Measure.le_iff'.mp Measure.sub_le univ).trans hm)
  let S := {x | t < |(v x).toReal|}
  have hsub : S ⊆ gapSet 0 v t := by
    intro x hx
    change t < |(v x).toReal| at hx
    rw [abs_of_nonpos (EReal.toReal_nonpos (hv0 x))] at hx
    have hx' : v x ≠ ⊥ := by
      intro he
      rw [he,EReal.toReal_bot,neg_zero] at hx
      exact lt_asymm ht hx
    change v x < (0:EReal) + ↑(-t)
    rw [zero_add, ← EReal.coe_toReal (hv.1.noTop x) hx', EReal.coe_lt_coe_iff]
    linarith
  have bound := (Measure.le_iff'.mp hvol _).trans
    (le_iSup (fun w : admissibleTests k Ω =>
      hessianMeasure k (liftField w.val) (gapSet 0 v t)) ⟨z,hz⟩)
  change c * dx Ω _ ≤ cap k (hessianMeasure k) _ at bound
  have he : ENNReal.ofReal t ^ k * dx Ω S ≤ d/c := by
    apply (ENNReal.le_div_iff_mul_le (.inl hc) (.inr hd)).mpr
    rw [mul_assoc, mul_comm (dx Ω S)]
    exact (mul_le_mul_right ((mul_le_mul_right (measure_mono hsub) _).trans bound) _).trans hcap
  have hr := ENNReal.toReal_mono (ENNReal.div_ne_top hd hc) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le] at hr
  exact hr


/-- A single bound on arbitrary sets, uniform in the entire mass class. -/
theorem stability_integral (hk : 2 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    {d : ℝ≥0∞} (hd : d ≠ ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, BoundaryClass k (hessianMeasure k) v →
      hessianMeasure k v univ ≤ d → ∀ (E : Set Ω) (a : ℝ), 0 < a →
      (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
        ENNReal.ofReal (a * (dx Ω).real E + 4*M / a^(k-1)) := by
  let _ := stability_volume_finite ho
  obtain ⟨M,hM,hdist⟩ := stability_distribution (by omega : 1 ≤ k) hkn ho hd
  refine ⟨M,hM,?_⟩
  intro v hv hm E a ha
  rw [← measureReal_restrict_apply_univ E]
  refine dyadic_tail_integral hk hv.1.upper.measurable.ereal_toReal.norm hM ?_ ha
  intro t ht
  apply le_trans _ (hdist v hv hm t ht)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top (dx Ω) _)
    (Measure.le_iff'.mp Measure.restrict_le_self _)) (pow_pos ht k).le

/-- Uniform L¹ bound obtained by choosing the cutoff equal to one. -/
theorem stability_bound (hk : 2 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω) :
    ∀ d : ℝ≥0∞, d ≠ ∞ → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ v, BoundaryClass k (hessianMeasure k) v → hessianMeasure k v univ ≤ d →
      (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ C := by
  intro d hd
  obtain ⟨M,_,h⟩ := stability_integral hk hkn ho hd
  refine ⟨ENNReal.ofReal ((dx Ω).real univ + 4*M), ENNReal.ofReal_ne_top,?_⟩
  intro v hv hm
  simpa using h v hv hm univ 1 one_pos

/-- Uniform absolute continuity of the L¹ integrals for data of bounded mass. -/
theorem stability_uniform_integrability (hk : 2 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    {d : ℝ≥0∞} (hd : d ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set Ω, dx Ω E ≤ δ →
      ∀ v, BoundaryClass k (hessianMeasure k) v → hessianMeasure k v univ ≤ d →
      (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε := by
  by_cases he : ε = ∞
  · subst ε
    exact ⟨1, one_pos, fun _ _ _ _ _ => le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  obtain ⟨M,hM,h⟩ := stability_integral hk hkn ho hd
  let a := max 1 (8*M / ε.toReal)
  have h1 : 1 ≤ a := le_max_left _ _
  have ha : 0 < a := one_pos.trans_le h1
  have ht : 4*M / a^(k-1) ≤ ε.toReal / 2 := by
    have hl : 8*M / ε.toReal ≤ a^(k-1) :=
      (le_max_right _ _).trans (le_self_pow₀ h1 (by omega))
    apply (div_le_iff₀ (pow_pos ha _)).mpr
    linarith [(div_le_iff₀ hp).mp hl]
  refine ⟨ENNReal.ofReal (ε.toReal / 2 / a), ENNReal.ofReal_pos.mpr (by positivity),?_⟩
  intro E hE v hv hm
  refine (h v hv hm E a ha).trans ((ENNReal.ofReal_le_iff_le_toReal he).mpr ?_)
  have hlow : (dx Ω).real E ≤ ε.toReal / 2 / a := by
    have hδ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_ofReal (by positivity)] at hδ
  linarith [(le_div_iff₀ ha).mp hlow]

/-- The compact-tail estimate in the stability proof of Theorem 1.3. -/
theorem stability_tight (hk : 2 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω) :
    ∀ d : ℝ≥0∞, d ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set Ω, IsCompact K ∧ ∀ v, BoundaryClass k (hessianMeasure k) v →
      hessianMeasure k v univ ≤ d →
      (∫⁻ x in Kᶜ, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε := by
  intro d hd ε hε
  let _ := ho.1.locallyCompactSpace
  let _ := stability_volume_finite ho
  obtain ⟨δ,hδ,hs⟩ := stability_uniform_integrability hk hkn ho hd hε
  obtain ⟨K,_,hK,hsmall⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top (dx Ω) univ) hδ.ne'
  rw [show univ \ K = Kᶜ by ext x; simp] at hsmall
  exact ⟨K,hK,hs Kᶜ hsmall.le⟩

end Hessian.Verified
