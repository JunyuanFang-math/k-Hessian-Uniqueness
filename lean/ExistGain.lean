import ExistMain

/-! Replacement by a maximum with a constant-density solution. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω D : Set (Point n)}

/-- The maximum of two admissible functions with a common boundary
trace has mass at most that of the first function. The proof uses
compact perturbations and does not require finite mass. -/
theorem common_trace_mass (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {p u : D → ℝ} (hp : Phi k (liftField p)) (hu : Phi k (liftField u))
    (ht : Tendsto (fun x => p x - u x) (cocompact D) (𝓝 0)) :
    hessianMeasure k (liftField p ⊔ liftField u) univ ≤ hessianMeasure k (liftField p) univ := by
  have C := (local_laws hk hkn ho).1.calculus ho
  have hl := C.continuity (fun i => hp.maximum (C.shift hu i).1)
    (hp.maximum hu) (C.approxShift hp hu)
  apply (hl.2 _ isOpen_univ).trans
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  refine Eventually.of_forall fun i => ?_
  obtain ⟨K,hK,houtside⟩ := mem_cocompact.mp (ht.eventually_const_lt
    (neg_neg_of_pos (stepSize_pos i)))
  refine (patch_balance hk hkn ho (hp.maximum (C.shift hu i).1) hp hK ?_
    MeasurableSet.univ (subset_univ K)).le
  intro x hx
  apply sup_eq_left.mpr
  simp only [shifted,liftField,← EReal.coe_add,EReal.coe_le_coe_iff]
  have hx' : -stepSize i < p x - u x := houtside hx
  linarith

/-- For f ≤ c in R take the maximum of w and the solution with density c
and trace w. The maximum still has density at least f in the sense of
measures. Its total mass on R is bounded above by c times the volume. -/
theorem constant_gain (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    {b : Ω → ℝ} {f : Point n → ℝ} (hf : Continuous f)
    {R : Set Ω} (hr : IsOpen R) {c : ℝ} (hfc : ∀ x ∈ patch R, f x ≤ c)
    {w : Ω → ℝ} (hw : w ∈ competitors k (dataMeasure Ω f) b)
    {p : patch R → ℝ} (hp : Continuous p) (hpk : Phi k (liftField p))
    (hpm : hessianMeasure k (liftField p) = ENNReal.ofReal c • dx (patch R))
    (ht : Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0)) :
    ∃ v ∈ competitors k (dataMeasure Ω f) b, w ≤ v ∧
      hessianMeasure k (liftField v) R ≤ ENNReal.ofReal c * dx Ω R := by
  obtain ⟨hw,hwk,hbw,hw0,hwf⟩ := hw
  let u := w ∘ inc R
  let q := p ⊔ u
  have hD := Restriction.isOpen ho.1 R
  have he := embedding ho.1 R
  have hu : Phi k (liftField u) := admissible ho.1 R hwk
  have hq : liftField q = liftField p ⊔ liftField u := by
    funext y
    simp only [q,liftField,Pi.sup_apply]
    rcases le_total (p y) (u y) with h|h
    · rw [sup_eq_right.mpr h,sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h)]
    · rw [sup_eq_left.mpr h,sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h)]
  have hqk : Phi k (liftField q) := hq.symm ▸ hpk.maximum hu
  have hqm : (dataMeasure Ω f).comap (inc R) ≤ hessianMeasure k (liftField q) := by
    rw [hq]
    apply maximum_all hk hkn hD hpk hu
    · rw [hpm,← withDensity_const,show (dataMeasure Ω f).comap (inc R) =
          dataMeasure (patch R) f from (patch_density ho.1 R hf).symm]
      exact withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal
        (hfc y.val y.property))
    · have hm := (hessian_graph hk hkn ho.1 hwk).patch_eq ho.1 R
        (hessian_graph hk hkn hD (admissible ho.1 R hwk))
      change _ ≤ hessianMeasure k (liftField w ∘ inc R)
      rw [hm]
      apply Measure.le_iff'.mpr
      intro A
      rw [he.measurableEmbedding.comap_apply,he.measurableEmbedding.comap_apply]
      exact Measure.le_iff'.mp hwf _
  have hqt : Tendsto (fun y => q y - w (inc R y)) (cocompact (patch R)) (𝓝 0) := by
    have h := ht.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_self] at h
    refine h.congr fun y => ?_
    change max (p y - w (inc R y)) 0 = max (p y) (w (inc R y)) - w (inc R y)
    rcases le_total (p y) (w (inc R y)) with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
    · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  obtain ⟨v,hv,hvk,hwv,hi,hout,hvf,hvr⟩ := raise_patch hk hkn ho.1 hr hw hwk (p := q)
    (hp.sup (hw.comp he.continuous)) hqk (fun y => le_sup_right) hqt hwf hqm
  have hv0 : ∀ x, v x ≤ 0 := by
    have C := (local_laws hk hkn hD).1.calculus hD
    have hz := (Homogeneity.laws hD C hk).constant 0
    have hp0 : liftField p ≤ constantField (patch R) 0 := by
      apply compare_from_max hk hkn hD (ho.2.2.2.1.subset (patch_subset R))
        (maximum_all hk hkn hD) hpk hz.1
      · intro δ hδ
        filter_upwards [ht.eventually_lt_const hδ] with y hy
        change (↑(p y) : EReal) ≤ ↑(0 : ℝ) + ↑δ
        rw [← EReal.coe_add,EReal.coe_le_coe_iff]
        have hy' : w (inc R y) ≤ 0 := hw0 _
        linarith
      · rw [hz.2]
        exact bot_le
    intro x
    by_cases hx : x ∈ R
    · rw [← hr.interior_eq,← range_inc] at hx
      obtain ⟨y,rfl⟩ := hx
      rw [hi]
      exact sup_le (EReal.coe_le_coe_iff.mp (hp0 y)) (hw0 _)
    rw [hout x hx]
    exact hw0 x
  refine ⟨v,⟨hv,hvk,hbw.trans hwv,hv0,hvf⟩,hwv,?_⟩
  rw [hvr,hq]
  apply (common_trace_mass hk hkn hD hpk hu ht).trans
  have hm := congrArg (fun μ : Measure Ω => μ univ) (volume_map ho.1 R)
  simp only [Measure.map_apply he.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,hr.interior_eq] at hm
  simp only [hpm,smul_apply,smul_eq_mul,hm,le_refl]

end Hessian.Verified
