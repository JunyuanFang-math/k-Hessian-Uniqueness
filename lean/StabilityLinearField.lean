import StabilityLinearPair
import StabilityLinearPoint

/-! The linear endpoint of stability. For the bounded barrier approximants
aⱼ of v, the fields bⱼ = max(aⱼ, −1/(j+1)) agree with aⱼ near the boundary.
Apply the compactly supported estimate to their smooth differences, then
let j tend to infinity. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
namespace LinearField
variable {n : ℕ} {Ω : Set (Point n)} {d : ℝ≥0∞}

/-- Construct the bounded approximants and their near-zero truncations
with the same mass bound as the original field. -/
private theorem pairs (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    {v : FieldOn Ω} (hv : BoundaryClass 1 (hessianMeasure 1) v)
    (hm : hessianMeasure 1 v univ ≤ d) :
    ∃ a b : ℕ → FieldOn Ω, LocalL1 (dx Ω) a v ∧ ∀ j,
      Phi 1 (a j) ∧ Phi 1 (b j) ∧ a j ≤ b j ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, a j x = b j x) ∧
      hessianMeasure 1 (a j) univ ≤ d ∧ hessianMeasure 1 (b j) univ ≤ d ∧
      (∀ x, -stepSize j ≤ (b j x).toReal) := by
  obtain ⟨r,hc,hp,hnr,ht⟩ := ho.2.2.2.2
  have hr : ExhaustionFunction 1 r := ⟨hc,hp,hnr,ht⟩
  have H := (local_laws le_rfl hn ho.1).1.calculus ho.1
  have hv0 := boundary_nonpositive le_rfl hn ho hv
  let a (j : ℕ) := v ⊔ barrier r j
  let b (j : ℕ) := a j ⊔ constantField Ω (stepSize j)
  have hmass {w : FieldOn Ω} (hw : Phi 1 w) (hwv : v ≤ w) (hw0 : w ≤ 0) :
      hessianMeasure 1 w univ ≤ d :=
    (lemma_5_1 le_rfl hn ho hv ((paperPhi_iff le_rfl hn ho.1).mpr hw) hwv hw0).2.trans hm
  refine ⟨a,b,hr.limit H hv.1 hv0,?_⟩
  intro j
  have ha : Phi 1 (a j) := hv.1.maximum (hr.phi H j)
  have hb : Phi 1 (b j) := ha.maximum ((Homogeneity.laws ho.1 H le_rfl).constant (stepSize j)).1
  have ha0 : a j ≤ 0 := sup_le hv0 (hr.nonpos j)
  have hneg : (↑(-stepSize j) : EReal) < 0 := by
    rw [← EReal.coe_zero,EReal.coe_lt_coe_iff]
    exact neg_neg_of_pos (stepSize_pos j)
  have hb0 : b j ≤ 0 := sup_le ha0 (fun _ => hneg.le)
  have hz : ZeroTrace (a j) := (hr.bounds hv0 j).1
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp (Tendsto.eventually_const_lt hneg hz)
  refine ⟨ha,hb,le_sup_left,⟨K,hK,?_⟩,hmass ha le_sup_left ha0,
    hmass hb (le_sup_left.trans le_sup_left) hb0,?_⟩
  · intro x hx
    exact (sup_eq_left.mpr (hsub hx).le).symm
  · intro x
    have hle : (↑(-stepSize j) : EReal) ≤ b j x := le_sup_right
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) (hb.noTop x)

/-- Let the truncation level tend to zero while the lower field tends to v. -/
private theorem limit {v : FieldOn Ω} {E : Set Ω} {A : ℝ}
    {a b : ℕ → FieldOn Ω} (hl : LocalL1 (dx Ω) a v)
    (hi : ∀ j, IntegrableOn (fun x => (a j x).toReal) E (dx Ω))
    (hj : ∀ j, IntegrableOn (fun x => (b j x).toReal) E (dx Ω))
    (hv : IntegrableOn (fun x => (v x).toReal) E (dx Ω))
    (hv0 : v ≤ 0) (hb : ∀ j x, -stepSize j ≤ (b j x).toReal)
    (hE : IsCompact E) (ho : IsOpen Ω)
    (h : ∀ j, (∫ x in E, ((b j x).toReal - (a j x).toReal) ∂dx Ω) ≤ A) :
    (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ENNReal.ofReal A := by
  let _ := Locality.finite_dx ho
  have ha : Tendsto (fun j => ∫ x in E, (a j x).toReal ∂dx Ω) atTop
      (𝓝 (∫ x in E, (v x).toReal ∂dx Ω)) := by
    refine tendsto_integral_of_L1 _ hv.aestronglyMeasurable (Eventually.of_forall hi) ?_
    simpa only [ofReal_norm,← Real.norm_eq_abs] using hl E hE
  have hs : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (hs.neg.const_mul ((dx Ω).real E)).sub ha
  rw [neg_zero,mul_zero,zero_sub] at ht
  have hle : -(∫ x in E, (v x).toReal ∂dx Ω) ≤ A := by
    apply le_of_tendsto ht
    filter_upwards with j
    refine le_trans ?_ (h j)
    rw [integral_sub (hj j) (hi j)]
    refine sub_le_sub ?_ le_rfl
    have h0 : (∫ _ in E, -stepSize j ∂dx Ω) ≤ ∫ x in E, (b j x).toReal ∂dx Ω :=
      integral_mono (integrableOn_const hE.measure_lt_top.ne) (hj j) (hb j)
    rwa [setIntegral_const,smul_eq_mul] at h0
  rw [← ofReal_integral_eq_lintegral_ofReal hv.integrable.abs
    (Eventually.of_forall fun x => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [show ∀ x, |(v x).toReal| = -(v x).toReal from
    fun x => abs_of_nonpos (EReal.toReal_nonpos (hv0 x)),integral_neg]
  exact hle

end LinearField

/-- The estimate on compact sets depends only on the domain, the common
mass bound and ε. No boundary regularity is assumed. -/
theorem linear_field {n : ℕ} {Ω : Set (Point n)} (hn : 1 ≤ n)
    (ho : Hyperconvex 1 Ω) {d : ℝ≥0∞} (hd : d ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, BoundaryClass 1 (hessianMeasure 1) v →
      hessianMeasure 1 v univ ≤ d → ∀ E : Set Ω, IsCompact E →
      (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
        ENNReal.ofReal (ε + C * (dx Ω).real E) := by
  obtain ⟨C,hC,hg⟩ := linear_point_bound hn ho.2.2.2.1 (2 * (d.toReal + 1)) ε
    (by positivity) he
  refine ⟨C,hC,?_⟩
  intro v hv hm E hE
  have H := (local_laws le_rfl hn ho.1).1.calculus ho.1
  obtain ⟨a,b,hl,h⟩ := LinearField.pairs hn ho hv hm
  refine LinearField.limit hl (fun j => (H.graph (h j).1).integrable E hE)
    (fun j => (H.graph (h j).2.1).integrable E hE) ((H.graph hv.1).integrable E hE)
    (boundary_nonpositive le_rfl hn ho hv) (fun j => (h j).2.2.2.2.2.2) hE ho.1 ?_
  intro j
  obtain ⟨ha,hb,hab,hs,ma,mb,_⟩ := h j
  obtain ⟨g,ht,hlim⟩ := linear_pair hn ho.1 ha hb hab hs hd ma mb
  apply le_of_tendsto (hlim E hE)
  filter_upwards [ht] with i hi
  rw [Measure.real, dx, ho.1.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
  exact hg _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 _ (hE.image continuous_subtype_val)

end Hessian.Verified
