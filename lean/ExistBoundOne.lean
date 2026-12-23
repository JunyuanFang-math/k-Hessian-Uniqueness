import Stability

/-! The linear case of (5.6). The translated quadratic and the scaling
of the two fields keep the constant explicit in the argument of
StabilityLinearSmooth and StabilityLinearField. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.BoundOne
open SmoothIBP
variable {n : ℕ} {Ω : Set (Point n)} {K : Set (Point n)} {g : Point n → ℝ}

private theorem laplace_green {q : Point n → ℝ} (hK : IsCompact K)
    (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q) (hz : ∀ x ∉ K, g x = 0) :
    (∫ x in K, q x * F 1 g x) = ∫ x in K, g x * F 1 q x := by
  let A := fun i j : Fin n => fun _ : Point n => if i = j then (1 : ℝ) else 0
  have h (p : Point n → ℝ) (x) : lin A p x = F 1 p x := by
    simp [lin, A, F, Sigma.sigma_one, Matrix.trace]
  have he := green (A := A) hK hg hq (fun _ _ => contDiff_const) hz
    (fun _ _ i j => by simp [A,eq_comm]) (fun _ _ j => by simp [D,A])
  simp_rw [h] at he
  exact he

/-- The test centered at a gives a factor d²/2 against the total
variation of the Laplacian. -/
private theorem smooth (hn : 1 ≤ n) (a : Point n) (d : ℝ)
    (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2)
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hs : ∃ L : Set (Point n), IsCompact L ∧ L ⊆ Ω ∧ ∀ x ∉ L, g x = 0)
    {M : ℝ} (hm : (∫ x, |F 1 g x|) ≤ 2 * M) (T : Set (Point n)) :
    (∫ x in T, g x) ≤ d^2 * M := by
  let q : Point n → ℝ := fun x => Quadratic.q (1/2) 0 (x-a)
  have hq : ContDiff ℝ 2 q := (Quadratic.smooth _ _).comp (contDiff_id.sub contDiff_const)
  have hqn (x : Point n) : F 1 q x = n := by
    have he : hessian q x = hessian (Quadratic.q (1/2) 0) (x-a) := by
      have hg' : fderiv ℝ q = fun y => fderiv ℝ (Quadratic.q (1/2) 0) (y-a) :=
        funext fun y => fderiv_comp_sub (f := Quadratic.q (1/2) 0) a
      rw [hessian,hg',fderiv_comp_sub]
      rfl
    rw [F,he,← F,Quadratic.density]
    simp
  obtain ⟨L,hL,hLΩ,hz⟩ := hs
  obtain ⟨hig,hi⟩ := linear_integrable hL hg hz
  have htest := laplace_green hL hg hq hz
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  refine le_trans (setIntegral_le_integral hig (Eventually.of_forall hg0)) ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ x in L, g x * F 1 q x := by
      refine setIntegral_mono_on (hg.continuous.continuousOn.integrableOn_compact hL)
        ((hg.continuous.mul (continuous_F 1 hq)).continuousOn.integrableOn_compact hL)
        hL.measurableSet (fun x _ => ?_)
      rw [hqn]
      exact le_mul_of_one_le_right (hg0 x) hn'
    _ = ∫ x in L, q x * F 1 g x := htest.symm
    _ ≤ ∫ x in L, (d^2/2) * |F 1 g x| := by
      refine setIntegral_mono_on
        ((hq.continuous.mul (continuous_F 1 hg)).continuousOn.integrableOn_compact hL)
        (hi.abs.const_mul _).integrableOn hL.measurableSet (fun x hx => ?_)
      have hqR : |q x| ≤ d^2/2 := by
        have hnq : 0 ≤ Quadratic.normSq (x-a) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        unfold q Quadratic.q
        rw [abs_of_nonneg (by positivity)]
        linarith [show Quadratic.normSq (x-a) ≤ d^2 from ha ⟨x,hLΩ hx⟩]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right hqR (abs_nonneg _)))
    _ ≤ d^2/2 * (2 * M) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.abs
        (Eventually.of_forall fun _ => abs_nonneg _)).trans hm) (by positivity)
    _ = d^2 * M := by ring

/-- Scaling both fields by t leaves an error of d²/t after division. -/
private theorem pair (hn : 1 ≤ n) (ho : IsOpen Ω) (a : Point n) (d : ℝ) (hd : 0 < d)
    (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2)
    {u w : FieldOn Ω} (hu : Phi 1 u) (hw : Phi 1 w) (hle : u ≤ w)
    (hs : ∃ K, IsCompact K ∧ ∀ x ∉ K, u x = w x) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (hmu : hessianMeasure 1 u univ ≤ m) (hmw : hessianMeasure 1 w univ ≤ m)
    (E : Set Ω) (hE : IsCompact E) :
    (∫ x in E, ((w x).toReal - (u x).toReal) ∂dx Ω) ≤ d^2 * m.toReal := by
  have C := (local_laws le_rfl hn ho).1.calculus ho
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := d^2/ε
  have ht : 0 < t := by unfold t; positivity
  have mass {v : FieldOn Ω} (hv : Phi 1 v) (hmv : hessianMeasure 1 v univ ≤ m) :
      hessianMeasure 1 (fun x => (↑t : EReal) * v x) univ ≤ ENNReal.ofReal t * m := by
    rw [Homogeneity.scale ho C hv ht, pow_one,smul_apply,smul_eq_mul]
    exact mul_le_mul_right hmv _
  obtain ⟨K,hK,he⟩ := hs
  obtain ⟨g,hg,hlim⟩ := linear_pair hn ho (hu.positive_multiple ht) (hw.positive_multiple ht)
    (fun x => mul_le_mul_of_nonneg_left (hle x) (EReal.coe_nonneg.mpr ht.le))
    ⟨K,hK,fun x hx => by rw [he x hx]⟩ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
    (mass hu hmu) (mass hw hmw)
  have hl := hlim E hE
  simp only [EReal.toReal_mul,EReal.toReal_coe,← mul_sub, integral_const_mul] at hl
  apply le_of_mul_le_mul_left _ ht
  apply le_of_tendsto hl
  filter_upwards [hg] with i hi
  have h := smooth hn a d ha hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 (Subtype.val '' E)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at h
  refine h.trans_eq ?_
  have hte : t * ε = d^2 := div_mul_cancel₀ _ hε.ne'
  linear_combination -hte

variable {d : ℝ≥0∞}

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

end Hessian.Verified.BoundOne

namespace Hessian.Verified

/-- The bound in (5.6) at k = 1 for an arbitrary containing ball. -/
theorem bound_one {n : ℕ} {Ω : Set (Point n)} (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    (v : FieldOn Ω) (hv : BoundaryClass 1 (hessianMeasure 1) v)
    (a : Point n) (d : ℝ) (hd : 0 < d) (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2) :
    (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
      ENNReal.ofReal (d^2 * (hessianMeasure 1 v).real univ) := by
  let _ := ho.1.locallyCompactSpace
  have C := (local_laws le_rfl hn ho.1).1.calculus ho.1
  let _ := boundary_finite C hv
  let f := fun x => ENNReal.ofReal |(v x).toReal|
  let μ := (dx Ω).withDensity f
  obtain ⟨u,w,hl,h⟩ := BoundOne.pairs hn ho hv le_rfl
  have hbound (E : Set Ω) (hE : IsCompact E) :
      μ E ≤ ENNReal.ofReal (d^2 * (hessianMeasure 1 v).real univ) := by
    unfold μ
    rw [withDensity_apply f hE.measurableSet]
    refine BoundOne.limit hl (fun j => (C.graph (h j).1).integrable E hE)
      (fun j => (C.graph (h j).2.1).integrable E hE) ((C.graph hv.1).integrable E hE)
      (boundary_nonpositive le_rfl hn ho hv) (fun j => (h j).2.2.2.2.2.2) hE ho.1 ?_
    intro j
    obtain ⟨hu,hw,hle,hs,hmu,hmw,_⟩ := h j
    exact BoundOne.pair hn ho.1 a d hd ha hu hw hle hs
      (measure_ne_top (hessianMeasure 1 v) univ) hmu hmw E hE
  let _ : IsFiniteMeasureOnCompacts μ :=
    ⟨fun E hE => (hbound E hE).trans_lt ENNReal.ofReal_lt_top⟩
  rw [← setLIntegral_univ, ← withDensity_apply f MeasurableSet.univ,
    MeasurableSet.univ.measure_eq_iSup_isCompact μ]
  exact iSup_le fun E => iSup_le fun _ => iSup_le (hbound E)

end Hessian.Verified
