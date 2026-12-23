import ExistLocal

/-! Approximation from above in the density and uniform approximation in
the boundary values for local Dirichlet problems of any order. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
namespace LocalDirichlet
variable {n k : ℕ} {D : Set (Point n)} {μ : Measure D} {q : D → ℝ}
    {u g : ℕ → D → ℝ} {w p : D → ℝ}

/-- In the comparison of two approximants, the lower measure bound for
the first and the upper measure bound for the second suffice. -/
private theorem approx_bound (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hq : Phi k (liftField q)) (hr : ∀ x, q x ∈ Icc (-2 : ℝ) (-1))
    (hu : ∀ i, Phi k (liftField (u i)))
    (hlow : ∀ i, μ ≤ hessianMeasure k (liftField (u i)))
    (hupp : ∀ i, hessianMeasure k (liftField (u i)) ≤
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
      refine (hupp j).trans (le_trans ?_ hl)
      refine add_le_add (hlow i) (Measure.le_iff'.mpr fun A => ?_)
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

/-- The error in the measures tends to zero on each compact set. -/
private theorem approx_measure_limit (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    (hq : Phi k (liftField q)) (hu : ∀ i, Phi k (liftField (u i)))
    (hlow : ∀ i, μ ≤ hessianMeasure k (liftField (u i)))
    (hupp : ∀ i, hessianMeasure k (liftField (u i)) ≤
      μ + ENNReal.ofReal (stepSize i) ^ k • hessianMeasure k (liftField q))
    (hp : Phi k (liftField p)) (he : ∀ i x, dist (u i x) (p x) ≤ 2 * stepSize i) :
    hessianMeasure k (liftField p) = μ := by
  let _ := ho.locallyCompactSpace
  have C := (local_laws hk hkn ho).1.calculus ho
  let _ := (C.graph hq).radon.1
  let _ := (C.graph (hu 0)).radon.1
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K hK =>
    (Measure.le_iff'.mp (hlow 0) K).trans_lt hK.measure_lt_top⟩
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
    refine le_trans (limsup_le_limsup ?_) hlim.limsup_eq.le
    exact Eventually.of_forall fun i => Measure.le_iff'.mp (hupp i) K
  · intro U _
    exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => Measure.le_iff'.mp (hlow i) U)

end LocalDirichlet
open LocalDirichlet
variable {n k : ℕ} {D : Set (Point n)}

/-- For prescribed nonnegative f and trace w, it suffices to solve
problems approximating both data uniformly, with the density above f. -/
theorem local_of_approx (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (f : Point n → ℝ) (hp : ∀ z, 0 ≤ f z) (w : D → ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ p : D → ℝ, ∃ a b : Point n → ℝ, Continuous p ∧
        Phi k (liftField p) ∧
        hessianMeasure k (liftField p) = (dx D).withDensity (fun x => ENNReal.ofReal (a x.val)) ∧
        Tendsto (fun x => p x - b x.val) (cocompact D) (𝓝 0) ∧
        (∀ x : D, f x.val ≤ a x.val ∧ a x.val ≤ f x.val + ε) ∧
        (∀ x : D, |b x.val - w x| ≤ ε)) :
    ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = (dx D).withDensity (fun x => ENNReal.ofReal (f x.val)) ∧
      Tendsto (fun x => p x - w x) (cocompact D) (𝓝 0) := by
  obtain ⟨q,c,hc,hq,hr,hqm⟩ := quadratic hk hkn ho hb
  let ε := fun i => min (stepSize i) (stepSize i ^ k * c)
  have hε (i) : 0 < ε i :=
    lt_min (stepSize_pos i) (mul_pos (pow_pos (stepSize_pos i) _) hc)
  choose u a b hu hphi hm ht hden htr using fun i => ha _ (hε i)
  let μ := (dx D).withDensity (fun x => ENNReal.ofReal (f x.val))
  have hlow (i) : μ ≤ hessianMeasure k (liftField (u i)) := by
    rw [hm i]
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hden i x).1)
  have hupp (i) : hessianMeasure k (liftField (u i)) ≤
      μ + ENNReal.ofReal (stepSize i) ^ k • hessianMeasure k (liftField q) := by
    unfold μ
    rw [hm i,hqm,← density f hp hc i]
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal
      ((hden i x).2.trans (add_le_add_right (min_le_right _ _) _)))
  have herr (i) (x : D) : |b i x.val - w x| ≤ stepSize i :=
    (htr i x).trans (min_le_left _ _)
  have hub := approx_bound hk hkn ho hb hq hr hphi hlow hupp
    (g := fun i x => b i x.val) (w := w) ht herr
  obtain ⟨p,hpc,hun,he,hpt⟩ := LocalDirichlet.limit hu hub
    (g := fun i x => b i x.val) (w := w) ht herr
  have hpp := uniform_phi hk hkn ho hu hphi hun
  exact ⟨p,hpc,hpp,approx_measure_limit hk hkn ho hq hphi hlow hupp hpp he,hpt⟩

end Hessian.Verified
