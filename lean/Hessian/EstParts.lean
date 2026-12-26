import Hessian.EstTest

/-! The integration by parts estimate on the diagonal of Theorem 4.3 of [46]. -/

open MeasureTheory Set Hessian.MatrixPart
noncomputable section
namespace TW2
variable {n k l m : ℕ} {U V W : Set (Space n)} {u φ : FieldFn n}

private theorem neg_pow_dir (hU : IsOpen U) (hu : Input k U u) (m : ℕ)
    {x : Space n} (hx : x ∈ U) (i : Fin n) :
    dir (basisVec i) (fun y => (-u y)^(m+1)) x =
      -((m:ℝ)+1) * |u x|^m * dir (basisVec i) u x := by
  have hd := (hu.smooth.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  rw [dir, (hd.hasFDerivAt.fun_neg.pow (m+1)).fderiv, abs_of_nonpos (hu.nonpos x hx)]
  simp only [smul_apply, neg_apply, smul_eq_mul, Nat.add_sub_cancel, dir]
  ring

private theorem power_pair (hkn : k ≤ n) (hl : l < k) (hU : IsOpen U)
    (hu : Input k U u) (m : ℕ) {x : Space n} (hx : x ∈ U) :
    |u x|^(m+1) * F (l+1) u x - (((m:ℝ)+1) * ((l:ℝ)+1)) *
      (|u x|^m * ‖fderiv ℝ u x‖^2 * F l u x) ≤
      pairD l u (gradField (fun y => (-u y)^(m+1)) u) x := by
  let p := fun i => dir (basisVec i) u x
  have hs := (Hessian.TW2Bridge.cone_iff k _).mp (hu.smooth.2 x hx)
  have ha : Hessian.Chain.Admissible (l+1) (hess u x) :=
    ⟨hs.1.eq, fun j hj hjl => hs.2 j hj (hjl.trans hl)⟩
  have h := (Hessian.Sigma.newton_bounds p l (hl.trans_le hkn) ha).2
  have hnorm : p ⬝ᵥ p = ‖fderiv ℝ u x‖^2 := by
    rw [grad_norm_sq]
    simp only [p, dotProduct, sq]
  rw [hnorm, ← Hessian.TW2Bridge.minors_eq_sigma] at h
  have hp : ContDiffOn ℝ 1 (fun y => (-u y)^(m+1)) U :=
    (hu.smooth.1.of_le one_le_two).neg.pow _
  have hsum : (∑ i, ∑ j, tensor (hess u x) l i j *
      (dir (basisVec i) (fun y => (-u y)^(m+1)) x * dir (basisVec j) u x)) =
      -((m:ℝ)+1) * |u x|^m * Hessian.Chain.newton l (hess u x) p := by
    rw [Hessian.Sigma.tensor_eq l _ p hs.1.eq, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow_dir hU hu m hx i, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold p; ring
  rw [pair_gradField hU hu.smooth.1 hp l hx, hsum, ← abs_of_nonpos (hu.nonpos x hx)]
  have hp₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((m:ℝ)+1) * |u x|^m by positivity)
  have hp₂ := mul_nonneg (show 0 ≤ (l:ℝ) * |u x|^(m+1) by positivity)
    (F_nonneg_smooth hu.smooth hx hl)
  unfold F at hp₂ ⊢
  linarith only [hp₁,hp₂]

private theorem power_field_bound (m : ℕ) (x : Space n) (i : Fin n) :
    |gradField (fun y => (-u y)^(m+1)) u i x| ≤
      |u x|^m * ‖fderiv ℝ u x‖^2 + |u x|^(m+2) := by
  rw [gradField, abs_mul, abs_pow, abs_neg]
  refine (mul_le_mul_of_nonneg_left (dir_bound _ _ _) (pow_nonneg (abs_nonneg _) _)).trans ?_
  rw [pow_succ, pow_add, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  nlinarith [sq_nonneg (|u x| - ‖fderiv ℝ u x‖), mul_nonneg (abs_nonneg (u x))
    (norm_nonneg (fderiv ℝ u x))]

private theorem cutoff_recover {f g : FieldFn n} {C : ℝ} (hC : 0 ≤ C)
    (hV : Interior V U) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hf : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (he : ∀ x ∈ V, φ x = 1)
    (hfc : ContinuousOn f U) (hgc : ContinuousOn g U)
    (hfn : ∀ x ∈ U, 0 ≤ f x) (hgn : ∀ x ∈ U, 0 ≤ g x) :
    (∫ x in V, f x) ≤ (∫ x in W, φ x * (f x - C * g x)) + C * ∫ x in W, g x := by
  have hvw : V ⊆ W := by
    intro x hx
    apply hs
    apply subset_tsupport
    exact show φ x ≠ 0 by rw [he x hx]; exact one_ne_zero
  have h₁ : IntegrableOn (fun x => φ x * f x) W volume :=
    hW.int (hc.continuous.continuousOn.mul hfc)
  have h₂ : IntegrableOn (fun x => φ x * (f x - C * g x)) W volume :=
    hW.int (hc.continuous.continuousOn.mul (hfc.sub (continuousOn_const.mul hgc)))
  have h₃ : IntegrableOn (fun x => C * g x) W volume := (hW.int hgc).const_mul _
  calc
    _ = ∫ x in V, φ x * f x := by
      exact setIntegral_congr_fun hV.isOpen.measurableSet fun x hx => by rw [he x hx, one_mul]
    _ ≤ ∫ x in W, φ x * f x := by
      refine setIntegral_mono_set h₁ ?_ (Filter.Eventually.of_forall fun _ hx => hvw hx)
      filter_upwards [ae_restrict_mem hW.isOpen.measurableSet] with x hx
      exact mul_nonneg (hf x).1 (hfn _ (hW.sub hx))
    _ ≤ ∫ x in W, φ x * (f x - C * g x) + C * g x := by
      apply setIntegral_mono_on h₁ (h₂.add h₃) hW.isOpen.measurableSet
      intro x hx
      simp only [Pi.add_apply]
      rw [mul_sub]
      linarith only [mul_le_of_le_one_left (mul_nonneg hC (hgn x (hW.sub hx))) (hf x).2]
    _ = _ := by rw [integral_add h₂ h₃, integral_const_mul]

/-- The loss in the cutoff term is uniform in the input function. -/
theorem energy_parts (_hk : 2 ≤ k) (hkn : k ≤ n) (l m : ℕ)
    (hlm : l+1+(m+1) = k) (U V : Set (Space n)) (hU : IsOpen U)
    (hV : Interior V U) :
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      energy (l+1) (m+1) V u ≤ D * (mixed l m W u + energy l (m+2) W u) := by
  obtain ⟨W,φ,D,hW,hc,hs,hf,he,hD,hd⟩ := cutoff_exists hU hV
  let C := ((m:ℝ)+1) * ((l:ℝ)+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hl : l < k := by omega
  refine ⟨W, (n:ℝ)^3 * D + C, hW, by positivity, fun u hu => ?_⟩
  let f := fun x => |u x|^(m+1) * F (l+1) u x
  let g := fun x => |u x|^m * ‖fderiv ℝ u x‖^2 * F l u x
  let b := fun x => |u x|^m * ‖fderiv ℝ u x‖^2 + |u x|^(m+2)
  let w := fun x => (-u x)^(m+1)
  have hw : ContDiffOn ℝ 1 w U := (hu.smooth.1.of_le one_le_two).neg.pow _
  have hu' := hu.smooth.1.continuousOn.abs
  have hdu := (hu.smooth.1.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm
  have hF := continuous_F hU hu.smooth.1 l
  have hfc : ContinuousOn f U :=
    (hu'.pow (m+1)).mul (continuous_F hU hu.smooth.1 (l+1))
  have hgc : ContinuousOn g U := ((hu'.pow m).mul (hdu.pow 2)).mul hF
  have hbc : ContinuousOn b U := ((hu'.pow m).mul (hdu.pow 2)).add (hu'.pow (m+2))
  have hfn (x) (hx : x ∈ U) : 0 ≤ f x :=
    mul_nonneg (by positivity) (F_nonneg_smooth hu.smooth hx hl)
  have hgn (x) (hx : x ∈ U) : 0 ≤ g x :=
    mul_nonneg (by positivity) (F_nonneg_smooth hu.smooth hx hl.le)
  have htest := newton_test hkn hl hU hW hu.smooth hc hs (fun x => (hf x).1) hd
    (gradField w u) (gradField_cd hU hu.smooth.1 hw)
    (hfc.sub (continuousOn_const (c := C) |>.mul hgc)) hbc
    (fun _ hx => power_pair hkn hl hU hu m hx) (fun x _ i => power_field_bound m x i)
  have hbe : (∫ x in W, b x * F l u x) = mixed l m W u + energy l (m+2) W u := by
    simp only [b, add_mul, mixed, energy]
    exact integral_add (hW.int hgc) (hW.int ((hu'.pow (m+2)).mul hF))
  have hn : 0 ≤ energy l (m+2) W u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hW.isOpen.measurableSet] with x hx
    exact mul_nonneg (by positivity) (F_nonneg_smooth hu.smooth (hW.sub hx) hl.le)
  refine (cutoff_recover hC hV hW hc hs hf he hfc hgc hfn hgn).trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [← hbe]
    exact htest
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) hC

end TW2
