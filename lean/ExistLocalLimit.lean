import ExistLocalClosure

/-! Uniform comparison and passage to the limit for local Dirichlet problems. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.LocalDirichlet
variable {n k : ℕ} {D : Set (Point n)} {μ : Measure D} {q : D → ℝ}
    {u g : ℕ → D → ℝ} {w p : D → ℝ}

theorem step_limit : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The same quadratic perturbation absorbs the discrepancy in the
densities and the error in the boundary values. -/
theorem bound (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hq : Phi k (liftField q)) (hr : ∀ x, q x ∈ Icc (-2 : ℝ) (-1))
    (hu : ∀ i, Phi k (liftField (u i)))
    (hm : ∀ i, hessianMeasure k (liftField (u i)) =
      μ + ENNReal.ofReal (stepSize i) ^ k • hessianMeasure k (liftField q))
    (ht : ∀ i, Tendsto (fun x => u i x - g i x) (cocompact D) (𝓝 0))
    (hg : ∀ i x, |g i x - w x| ≤ stepSize i)
    (i j : ℕ) (x : D) : dist (u i x) (u j x) ≤ 2 * (stepSize i + stepSize j) := by
  have C := (local_laws hk hkn ho).1.calculus ho
  have hle (i j : ℕ) : u i x - u j x ≤ 2 * (stepSize i + stepSize j) := by
    let t := stepSize i + stepSize j
    have hpos : 0 < t := add_pos (stepSize_pos i) (stepSize_pos j)
    obtain ⟨ha,hl⟩ := C.addTest (hu i) hq t hpos
    have horder : hessianMeasure k (liftField (u j)) ≤
        hessianMeasure k (perturb (liftField (u i)) t q) := by
      refine le_trans ?_ hl
      rw [hm i,hm j]
      refine add_le_add (Measure.le_add_right le_rfl) (Measure.le_iff'.mpr fun A => ?_)
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_left (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (stepSize_pos i).le)) k) _
    have hcollar : CollarOrder (perturb (liftField (u i)) t q) (liftField (u j)) := by
      intro δ hδ
      filter_upwards [(ht i).eventually_lt_const (half_pos hδ),
        (ht j).eventually_const_lt (neg_lt_zero.mpr (half_pos hδ))] with y hy hy'
      simp only [perturb, liftField, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have h := mul_le_mul_of_nonneg_left (hr y).2 hpos.le
      unfold t at h ⊢
      linarith [(abs_le.mp (hg i y)).2,(abs_le.mp (hg j y)).1]
    have h := corollary_1_2 hk hkn ho hb ((paperPhi_iff hk hkn ho).mpr ha)
      ((paperPhi_iff hk hkn ho).mpr (hu j)) horder hcollar x
    simp only [perturb, liftField, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hlq := mul_le_mul_of_nonneg_left (hr x).1 hpos.le
    unfold t at h hlq
    linarith
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hle j i],hle i j⟩

theorem limit (hc : ∀ i, Continuous (u i))
    (hb : ∀ i j x, dist (u i x) (u j x) ≤ 2 * (stepSize i + stepSize j))
    (ht : ∀ i, Tendsto (fun x => u i x - g i x) (cocompact D) (𝓝 0))
    (hg : ∀ i x, |g i x - w x| ≤ stepSize i) :
    ∃ p : D → ℝ, Continuous p ∧ TendstoUniformly u p atTop ∧
      (∀ i x, dist (u i x) (p x) ≤ 2 * stepSize i) ∧
      Tendsto (fun x => p x - w x) (cocompact D) (𝓝 0) := by
  have hcauchy (x) : CauchySeq (fun i => u i x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (step_limit.eventually_lt_const
      (show 0 < ε / 4 by positivity))
    exact ⟨N,fun i hi j hj => (hb i j x).trans_lt (by linarith [hN i hi,hN j hj])⟩
  choose p hp using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have herr (i : ℕ) (x : D) : dist (u i x) (p x) ≤ 2 * stepSize i := by
    have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hp x))
      ((step_limit.const_add (stepSize i)).const_mul 2) (fun j => hb i j x)
    simpa only [add_zero] using h
  have hun : TendstoUniformly u p atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [step_limit.eventually_lt_const (half_pos hε)] with i hi x
    rw [dist_comm]
    exact (herr i x).trans_lt (by linarith)
  refine ⟨p,hun.continuous (Eventually.of_forall hc).frequently,hun,herr,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := (step_limit.eventually_lt_const (show 0 < ε / 6 by positivity)).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht i) _ (half_pos hε)] with x hx
  rw [Real.dist_eq,sub_zero,abs_lt] at hx ⊢
  have he := herr i x
  rw [Real.dist_eq,abs_le] at he
  constructor <;> linarith [abs_le.mp (hg i x)]

theorem local_l1 (ho : IsOpen D) (he : ∀ i x, dist (u i x) (p x) ≤ 2 * stepSize i) :
    LocalL1 (dx D) (fun i => liftField (u i)) (liftField p) := by
  let _ := Locality.finite_dx ho
  intro K hK
  have ht := ENNReal.tendsto_ofReal (step_limit.const_mul 2)
  rw [mul_zero, ENNReal.ofReal_zero] at ht
  have hlim := ENNReal.Tendsto.mul_const ht (b := dx D K) (Or.inr hK.measure_lt_top.ne)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) ?_
  intro i
  dsimp only
  rw [← setLIntegral_const]
  apply lintegral_mono
  intro x
  simpa only [liftField,EReal.toReal_coe,Real.dist_eq] using ENNReal.ofReal_le_ofReal (he i x)

/-- The error measure is a vanishing scalar multiple of a fixed Hessian
measure. Only its mass on compact sets enters the upper bound. -/
theorem measure_limit (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    (hq : Phi k (liftField q)) (hu : ∀ i, Phi k (liftField (u i)))
    (hm : ∀ i, hessianMeasure k (liftField (u i)) =
      μ + ENNReal.ofReal (stepSize i) ^ k • hessianMeasure k (liftField q))
    (hp : Phi k (liftField p)) (he : ∀ i x, dist (u i x) (p x) ≤ 2 * stepSize i) :
    hessianMeasure k (liftField p) = μ := by
  let _ := ho.locallyCompactSpace
  have C := (local_laws hk hkn ho).1.calculus ho
  let _ := (C.graph hq).radon.1
  have hle (i) : μ ≤ hessianMeasure k (liftField (u i)) := by
    rw [hm i]
    exact Measure.le_add_right le_rfl
  let _ := (C.graph (hu 0)).radon.1
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K hK =>
    (Measure.le_iff'.mp (hle 0) K).trans_lt hK.measure_lt_top⟩
  refine (C.continuity hu hp (local_l1 ho he)).unique ?_ (C.graph hp).radon
    (Locality.radon_of_compact μ)
  constructor
  · intro K hK
    have ht : Tendsto (fun i => ENNReal.ofReal (stepSize i) ^ k) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_pow (stepSize_pos _).le,
        zero_pow (Nat.one_le_iff_ne_zero.mp hk), ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (step_limit.pow k)
    have hlim := (ENNReal.Tendsto.mul_const ht (b := hessianMeasure k (liftField q) K)
      (Or.inr hK.measure_lt_top.ne)).const_add (μ K)
    rw [zero_mul,add_zero] at hlim
    simp only [hm,add_apply,smul_apply,smul_eq_mul]
    exact hlim.limsup_eq.le
  · intro U _
    exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => Measure.le_iff'.mp (hle i) U)

end Hessian.Verified.LocalDirichlet
