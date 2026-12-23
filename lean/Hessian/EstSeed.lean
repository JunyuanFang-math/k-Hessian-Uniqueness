import Hessian.EstNorm
import Hessian.EstMatrix
import Hessian.EstCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A local L¹ estimate for the gradient of nonpositive k-convex functions.
For v = ε - u, differentiating v arctan(Dᵢu/v) produces a term controlling
|Dᵢu|. The other terms are bounded by v and the Laplacian of u. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace TW2
variable {n k : ℕ} {U V W : Set (Space n)} {u φ : FieldFn n}

private lemma angle_lower {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Real.pi/4 * |t| ≤ t * Real.arctan (t/v) + Real.pi/4 * v := by
  have he : t * Real.arctan (t/v) = |t| * Real.arctan (|t|/v) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht, neg_div, Real.arctan_neg, neg_mul_neg]
  rw [he]
  rcases le_total |t| v with ht | ht
  · exact le_add_of_nonneg_of_le
      (mul_nonneg (abs_nonneg _) (Real.arctan_nonneg.mpr (by positivity)))
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have h := Real.arctan_mono ((one_le_div₀ hv).mpr ht)
  rw [Real.arctan_one] at h
  rw [mul_comm (Real.pi/4) |t|]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)

private lemma angle_remainder {v : ℝ} (hv : 0 < v) (t h : ℝ) :
    v * (1 / (1 + (t / v)^2) * ((h * v - t * (-t)) / v^2)) ≤ |h| + v := by
  have he : v * (1 / (1 + (t/v)^2) * ((h*v - t*(-t)) / v^2)) =
      (h * v^2 + v * t^2) / (v^2 + t^2) := by
    field_simp
    ring
  rw [he, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self h) (sq_nonneg v),
    mul_nonneg (abs_nonneg h) (sq_nonneg t), mul_nonneg hv.le (sq_nonneg v)]

private def angle (ε : ℝ) (i : Fin n) (u : FieldFn n) (x : Space n) :=
  (ε-u x) * Real.arctan (dir (basisVec i) u x / (ε-u x))

private lemma angle_cd (hU : IsOpen U) (hu : Input k U u) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) : ContDiffOn ℝ 1 (angle ε i u) U := by
  have hv : ContDiffOn ℝ 1 (fun x => ε - u x) U :=
    contDiffOn_const.sub (hu.smooth.1.of_le one_le_two)
  have hd := (dir_cd hU hu.smooth.1 (basisVec i)).div hv
    (fun x hx => (sub_pos.mpr ((hu.nonpos x hx).trans_lt hε)).ne')
  exact hv.mul hd.arctan

private lemma along_dir {x : Space n} (hu : DifferentiableAt ℝ u x) (v : Space n) :
    HasDerivAt (fun t : ℝ => u (x + t • v)) (dir v u x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt u (fderiv ℝ u x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hu.hasFDerivAt
  exact hd.comp_hasDerivAt 0 h

private lemma angle_point (hU : IsOpen U) (hu : Input k U u) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) {x : Space n} (hx : x ∈ U) :
    Real.pi/4 * |dir (basisVec i) u x| + dir (basisVec i) (angle ε i u) x ≤
      |hess u x i i| + (1 + Real.pi/4) * (ε + |u x|) := by
  have hd {f : FieldFn n} (h : ContDiffOn ℝ 1 f U) :=
    along_dir ((h.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx))
      (basisVec i)
  have hv := sub_pos.mpr ((hu.nonpos x hx).trans_lt hε)
  have h₁ := (hd (hu.smooth.1.of_le one_le_two)).const_sub ε
  have h₂ := hd (dir_cd hU hu.smooth.1 (basisVec i))
  have h := (hd (angle_cd hU hu hε i)).unique (h₁.fun_mul
    (h₂.fun_div h₁ (by simpa using hv.ne')).arctan)
  simp only [zero_smul, add_zero, dir_dir hU hu.smooth.1 hx] at h
  rw [h, abs_of_nonpos (hu.nonpos x hx)]
  linarith only [angle_lower hv (dir (basisVec i) u x),
    angle_remainder hv (dir (basisVec i) u x) (hess u x i i)]

private lemma angle_size (hu : Input k U u) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) {x : Space n} (hx : x ∈ U) :
    |angle ε i u x| ≤ Real.pi/2 * (ε + |u x|) := by
  have hv := sub_pos.mpr ((hu.nonpos x hx).trans_lt hε)
  rw [angle, abs_mul, abs_of_pos hv, abs_of_nonpos (hu.nonpos x hx), ← sub_eq_add_neg,
    mul_comm (Real.pi/2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hv.le

private lemma angle_weight (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hu : Input k U u)
    {D ε : ℝ} (hε : 0 < ε) (i : Fin n) {x : Space n} (hx : x ∈ U)
    (hp : 0 ≤ φ x ∧ φ x ≤ 1) (hD : ‖fderiv ℝ φ x‖ ≤ D) :
    Real.pi/4 * (φ x * |dir (basisVec i) u x|) +
        φ x * dir (basisVec i) (angle ε i u) x + dir (basisVec i) φ x * angle ε i u x ≤
      F 1 u x + (1 + Real.pi/4 + D * (Real.pi/2)) * (ε + |u x|) := by
  have h₁ := (mul_le_mul_of_nonneg_left (angle_point hU hu hε i hx) hp.1).trans
    (mul_le_of_le_one_left (by positivity) hp.2)
  have h₂ := (le_abs_self (dir (basisVec i) φ x * angle ε i u x)).trans
    ((abs_mul _ _).trans_le (mul_le_mul ((dir_bound φ x i).trans hD)
      (angle_size hu hε i hx) (abs_nonneg _) ((norm_nonneg _).trans hD)))
  linarith only [h₁,h₂,hess_entry_le hk hkn hu.smooth hx i i]

private lemma window_ibp (hU : IsOpen U) (hW : Interior W U) (hc : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ W) (hu : ContDiffOn ℝ 1 u U) (v : Space n) :
    (∫ x in W, φ x * dir v u x) = - ∫ x in W, dir v φ x * u x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (dir_support _ _ h))), zero_mul])]
  exact ibp hU hW.compact hW.inside hc (hs.trans subset_closure) hu v

private lemma weighted_integral (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U)
    (hW : Interior W U) (hu : Input k U u) (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hp : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {D ε : ℝ} (hD : ∀ x, ‖fderiv ℝ φ x‖ ≤ D)
    (hε : 0 < ε) (i : Fin n) :
    Real.pi/4 * (∫ x in W, φ x * |dir (basisVec i) u x|) ≤
      mass 1 W u + (1 + Real.pi/4 + D * (Real.pi/2)) * (volume.real W * ε + size W u) := by
  let v := basisVec i
  let a := angle ε i u
  let B := 1 + Real.pi/4 + D * (Real.pi/2)
  have ha : ContDiffOn ℝ 1 a U := angle_cd hU hu hε i
  have hda : ContinuousOn (dir v a) U :=
    (ha.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn.clm_apply continuousOn_const
  have h₁ : IntegrableOn (fun x => Real.pi/4 * (φ x * |dir v u x|)) W volume :=
    hW.int (continuousOn_const.mul
      (hc.continuous.continuousOn.mul (dir_cd hU hu.smooth.1 v).continuousOn.abs))
  have h₂ : IntegrableOn (fun x => φ x * dir v a x) W volume :=
    hW.int (hc.continuous.continuousOn.mul hda)
  have h₃ : IntegrableOn (fun x => dir v φ x * a x) W volume :=
    hW.int ((dir_cd hU hc.contDiffOn v).continuousOn.mul ha.continuousOn)
  have h₄ := hW.int (continuous_F hU hu.smooth.1 1)
  have h₅ : IntegrableOn (fun x => B * (ε + |u x|)) W volume :=
    hW.int (continuousOn_const.mul (continuousOn_const.add hu.smooth.1.continuousOn.abs))
  have hi : (∫ x in W, Real.pi/4 * (φ x * |dir v u x|) +
      φ x * dir v a x + dir v φ x * a x) ≤
      ∫ x in W, F 1 u x + B * (ε + |u x|) :=
    setIntegral_mono_on ((h₁.add h₂).add h₃) (h₄.add h₅) hW.isOpen.measurableSet
      fun x hx => angle_weight hk hkn hU hu hε i (hW.sub hx) (hp x) (hD x)
  have h₁₂ : IntegrableOn (fun x => Real.pi/4 * (φ x * |dir v u x|) +
      φ x * dir v a x) W volume := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_add h₄ h₅,
    window_ibp hU hW (hc.of_le one_le_two) hs ha, add_assoc, neg_add_cancel, add_zero,
    integral_const_mul, integral_const_mul, integral_add (hW.int (continuousOn_const (c := ε)))
      (hW.int hu.smooth.1.continuousOn.abs), setIntegral_const, smul_eq_mul] at hi
  exact hi

/-- A common constant for all coordinate directions. -/
theorem dir_one (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hV : Interior V U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Input k U u → ∀ i : Fin n,
      (∫ x in V, |dir (basisVec i) u x|) ≤ C * size U u := by
  obtain ⟨W,φ,D,hW,hc,hs,hp,he,hD,hb⟩ := cutoff_exists hU hV
  have hVW : V ⊆ W := fun x hx => hs (subset_tsupport φ (show φ x ≠ 0 by rw [he x hx]; norm_num))
  obtain ⟨A,hA,hm⟩ := theorem3_1_linear n U W hU hW
  let B := 1 + Real.pi/4 + D * (Real.pi/2)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(A+B) / (Real.pi/4), by positivity, fun u hu i => ?_⟩
  have hu₁ : Input 1 U u := by
    refine ⟨⟨hu.smooth.1, fun x hx => ⟨(hu.smooth.2 x hx).1, ?_⟩⟩,hu.nonpos,hu.finite⟩
    exact fun j hj hj' => (hu.smooth.2 x hx).2 j hj (by omega)
  have hm' := hm u hu₁
  rw [pow_one] at hm'
  have hs' : size W u ≤ size U u :=
    setIntegral_mono_set hu.finite.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hW.sub hx)
  have hv : (∫ x in V, |dir (basisVec i) u x|) ≤ ∫ x in W, φ x * |dir (basisVec i) u x| := by
    calc
      _ = ∫ x in V, φ x * |dir (basisVec i) u x| :=
        setIntegral_congr_fun hV.isOpen.measurableSet fun x hx => by simp [he x hx]
      _ ≤ _ := setIntegral_mono_set (hW.int (hc.continuous.continuousOn.mul
        (dir_cd hU hu.smooth.1 (basisVec i)).continuousOn.abs))
        (Eventually.of_forall fun x => mul_nonneg (hp x).1 (abs_nonneg _))
        (Eventually.of_forall fun _ hx => hVW hx)
  have ht : Tendsto (fun ε : ℝ => mass 1 W u + B * (volume.real W * ε + size W u))
      (𝓝[>] 0) (𝓝 (mass 1 W u + B * size W u)) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((h.const_mul (volume.real W)).add_const (size W u)).const_mul B
      ).const_add (mass 1 W u)
  have hlim : Real.pi/4 * (∫ x in W, φ x * |dir (basisVec i) u x|) ≤
      mass 1 W u + B * size W u := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact weighted_integral hk hkn hU hW hu hc hs hp hb hε i
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (Real.pi/4), add_mul]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (hlim.trans (add_le_add hm' (mul_le_mul_of_nonneg_left hs' hB)))

theorem grad_one (hk : 2 ≤ k) (hkn : k ≤ n) : GradBound n k 0 1 := by
  intro U V hU hV
  obtain ⟨C,hC,h⟩ := dir_one hk hkn hU hV
  refine ⟨n*C, by positivity, fun u hu => ?_⟩
  have hd (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => |dir (basisVec i) u x|) (volume.restrict V) :=
    hV.int (dir_cd hU hu.smooth.1 (basisVec i)).continuousOn.abs
  simp only [gradMass, F, minors, Nat.cast_zero, zero_add, Real.rpow_one, mul_one]
  refine (integral_mono
    (hV.int (hu.smooth.1.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm)
    (integrable_finsetSum _ hd) (grad_le_sum u)).trans ?_
  rw [integral_finsetSum _ hd]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h u hu i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end TW2
