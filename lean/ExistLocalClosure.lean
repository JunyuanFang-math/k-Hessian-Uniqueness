import Stability

/-! Uniform limits of continuous k-convex representatives. -/
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Verified.LocalDirichlet
open Mollification Reg
variable {n k : ℕ} {D : Set (Point n)}

/-- The regularization of a continuous function is smooth on the whole
coordinate space, even when the function is defined only on the domain. -/
theorem smooth_reg (ho : IsOpen D) (E : CompactExhaustion D) {w : D → ℝ}
    (hw : Continuous w) (i : ℕ) : ContDiff ℝ ∞ (Mollification.reg E (liftField w) i) := by
  let _ := Locality.finite_dx ho
  have hi : Integrable (Extension.real Subtype.val (E i) (liftField w)) volume := by
    refine Extension.integrable ho.isOpenEmbedding_subtypeVal
      (ho.isOpenEmbedding_subtypeVal.measurableEmbedding.map_comap volume) (E.isCompact i) ?_
    simpa only [dx,liftField,EReal.toReal_coe] using
      (hw.continuousOn.integrableOn_compact (μ := dx D) (E.isCompact i))
  exact (bump n i).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bump n i).contDiff_normed hi.locallyIntegrable

private theorem relaxed_eq (ho : IsOpen D) (E : CompactExhaustion D)
    {a : ℕ → Point n → ℝ} {p : D → ℝ} (hp : Continuous p)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ E i, dist (p y) (a i y.val) < ε)
    (x : D) : relaxed a x.val = ↑(p x) := by
  obtain ⟨j,hj⟩ := E.exists_mem x
  refine le_antisymm ?_ (subseq_le_relaxed (φ := id) tendsto_id ?_)
  · have ht : Tendsto (fun i => p x + stepSize i) atTop (𝓝 (p x)) := by
      have he : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using he.const_add (p x)
    apply ge_of_tendsto (EReal.tendsto_coe.mpr ht)
    refine Eventually.of_forall fun m => relaxed_le ?_
    have hm := half_pos (stepSize_pos m)
    let U := E (j+1) ∩ {y | p y < p x + stepSize m / 2}
    have hU : U ∈ 𝓝 x := inter_mem (mem_interior_iff_mem_nhds.mp (E.subset_interior_succ _ hj))
      ((isOpen_lt hp continuous_const).mem_nhds (lt_add_of_pos_right _ hm))
    refine ⟨Subtype.val '' U, ?_, ?_⟩
    · rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x,mem_map,
        preimage_image_eq _ Subtype.val_injective]
      exact hU
    filter_upwards [eventually_ge_atTop (j+1), ha _ hm] with i hij hi z hz
    obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hz
    have h := hi y (E.subset hij hy)
    rw [Real.dist_eq] at h
    change p y < p x + stepSize m / 2 at hy'
    linarith [(abs_lt.mp h).1]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop j, ha _ hε] with i hij hi
    exact (dist_comm _ _).trans_lt (hi x (E.subset hij hj))

/-- Apply local viscosity closure to mollifications chosen on consecutive
compact sets of an exhaustion. -/
theorem uniform_phi (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {u : ℕ → D → ℝ} {p : D → ℝ} (hc : ∀ i, Continuous (u i))
    (hu : ∀ i, Phi k (liftField (u i))) (hl : TendstoUniformly u p atTop) :
    Phi k (liftField p) := by
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice D
  have hreg (i : ℕ) : ∃ a : Point n → ℝ, ContDiff ℝ ∞ a ∧
      (∀ x ∈ E i, closedCone k (hessian a x.val)) ∧
      ∀ x ∈ E i, dist (u i x) (a x.val) < stepSize i := by
    have h := cone_reg hkn ho E (hessian_graph hk hkn ho (hu i)) _ (E.isCompact i)
    have h' := Metric.tendstoUniformlyOn_iff.mp (Mollification.uniform ho E (hc i)
      (E.isCompact i)) _ (stepSize_pos i)
    obtain ⟨m,hm,hm'⟩ := (h.and h').exists
    exact ⟨_,smooth_reg ho E (hc i) m,hm,hm'⟩
  choose a hs hcone herr using hreg
  have he (x : D) : relaxed a x.val = ↑(p x) := by
    apply relaxed_eq ho E (hl.continuous (Eventually.of_forall hc).frequently) _ x
    intro ε hε
    have ht : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [Metric.tendstoUniformly_iff.mp hl _ (half_pos hε),
      ht.eventually_lt_const (half_pos hε)] with i hi hi' y hy
    exact (dist_triangle _ (u i y) _).trans_lt
      ((add_lt_add (hi y) ((herr i y hy).trans hi')).trans_eq (add_halves ε))
  have heq : liftField p = fun x : D => relaxed a x.val := funext fun x => (he x).symm
  rw [heq]
  refine Closure.local_phi hk hkn ho ?_ (fun x hx => (he ⟨x,hx⟩).trans_ne
    (EReal.coe_ne_top _)) (Eventually.of_forall fun x => (he x).trans_ne (EReal.coe_ne_bot _))
  intro K hK hKD
  have hK' : IsCompact ((Subtype.val : D → Point n) ⁻¹' K) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hKD]
    exact hK
  obtain ⟨j,hj⟩ := E.exists_superset_of_isCompact hK'
  filter_upwards [eventually_ge_atTop j] with i hij y hy
  exact ⟨((hs i).of_le (by simp)).contDiffAt,
    hcone i ⟨y,hKD hy⟩ (E.subset hij (hj hy))⟩

end Hessian.Verified.LocalDirichlet
