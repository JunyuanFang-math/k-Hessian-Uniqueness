import Hessian.GradientCutoff

/-! Selection of an interior maximizer in the gradient estimate. Freeze
the gradient direction there so that the auxiliary function is smooth
and has the same local maximum after multiplication by the gradient norm. -/
open TW2 Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Gradient

variable {n : ℕ} {U : Set (Space n)} {f : FieldFn n} {a : Space n} {r M : ℝ}

theorem select (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hr : 0 < r) (hp : 0 < M) (hsub : closedBall a r ⊆ U)
    (hM : ∀ y ∈ closedBall a r, M ≤ f y ∧ f y ≤ 3*M)
    (big : 18*r*M < r^2*‖fderiv ℝ f a‖) :
    ∃ (x v : Space n) (s : ℝ), x ∈ ball a r ∧ 0 < s ∧
      v = (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ f x) ∧
      ‖fderiv ℝ f x‖ = s ∧
      r^2*‖fderiv ℝ f a‖ ≤ cut a r x*s + 18*r*M ∧
      IsLocalMax (cut a r * dir v f + (s*(2*r/M)) • (f*f)) x := by
  let G (y : Space n) := cut a r y * ‖fderiv ℝ f y‖ + (2*r/M) * (f y * f y)
  have hc := (cut_cd a r).continuous
  have hcG : ContinuousOn G (closedBall a r) :=
    ((hc.continuousOn.mul (hf.continuousOn_fderiv_of_isOpen ho (by simp)).norm).add
      (continuousOn_const.mul (hf.continuousOn.mul hf.continuousOn))).mono hsub
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨a,mem_closedBall_self hr.le⟩ hcG
  let s := ‖fderiv ℝ f x‖
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ f x)
  have hbound : r^2 * ‖fderiv ℝ f a‖ ≤ cut a r x * s + 18*r*M := by
    calc
      _ ≤ G a := by
        simp only [G,cut,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,sub_zero]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_self_nonneg _))
      _ ≤ G x := hm (mem_closedBall_self hr.le)
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ (2*r/M) * (3*M * (3*M)) := by
            have hx0 := hp.le.trans (hM x hx).1
            exact mul_le_mul_of_nonneg_left
              (mul_self_le_mul_self hx0 (hM x hx).2) (by positivity)
          _ = _ := by field_simp; ring
  have hcut : ∀ y ∈ closedBall a r, 0 ≤ cut a r y := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have hpos : 0 < cut a r x * s := by linarith
  have hs : 0 < s := pos_of_mul_pos_right hpos (hcut x hx)
  have hx' : x ∈ ball a r := by
    have hcx := pos_of_mul_pos_left hpos hs.le
    rw [mem_ball,dist_eq_norm]
    unfold cut at hcx
    nlinarith [norm_nonneg (x-a)]
  have hv : ‖v‖ = s := (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _
  have he : dir v f x = s*s := by
    rw [dir,← InnerProductSpace.toDual_symm_apply]
    change inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq,hv,sq]
  refine ⟨x,v,s,hx',hs,rfl,rfl,hbound,?_⟩
  have hi : closedBall a r ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds hx') ball_subset_closedBall
  apply IsMaxOn.isLocalMax _ hi
  intro y hy
  have hle : dir v f y ≤ ‖fderiv ℝ f y‖ * s := by
    rw [← hv]
    exact le_trans (le_abs_self _) ((fderiv ℝ f y).le_opNorm v)
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he]
  calc
    _ ≤ cut a r y * (‖fderiv ℝ f y‖ * s) + s*(2*r/M)*(f y*f y) :=
      add_le_add (mul_le_mul_of_nonneg_left hle (hcut y hy)) le_rfl
    _ = G y * s := by unfold G; ring
    _ ≤ G x * s := mul_le_mul_of_nonneg_right (hm hy) hs.le
    _ = _ := by unfold G; dsimp only [s]; ring

/-- Reduce the center estimate to the estimate at the selected maximum. -/
theorem center_bound (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hr : 0 < r) (hp : 0 < M) (hsub : closedBall a r ⊆ U)
    (hM : ∀ y ∈ closedBall a r, M ≤ f y ∧ f y ≤ 3*M)
    (bound : ∀ (x v : Space n) (s : ℝ), x ∈ ball a r → 0 < s →
      v = (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ f x) →
      ‖fderiv ℝ f x‖ = s →
      IsLocalMax (cut a r * dir v f + (s*(2*r/M)) • (f*f)) x →
      cut a r x*s ≤ 15*(n:ℝ)^3*r*M) :
    ‖fderiv ℝ f a‖ ≤ (15*(n:ℝ)^3+18)*M/r := by
  apply (le_div_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hr
  rcases le_or_gt (r^2*‖fderiv ℝ f a‖) (18*r*M) with h|h
  · linarith [show 0 ≤ 15*(n:ℝ)^3*r*M by positivity]
  obtain ⟨x,v,s,hx,hs,hv,he,hb,hm⟩ := select ho hf hr hp hsub hM h
  linarith [bound x v s hx hs hv he hm]

end Hessian.Gradient
