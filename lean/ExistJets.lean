import ExistTaylorDef
import ExistObstacleUpper
import ExistPeanoContact

/-! The second order expansion at a point where the gradient is differentiable.
Upper and lower tests determine the Hessian density of its quadratic part. -/

open Filter Topology Set Metric
noncomputable section
namespace Hessian.Verified
namespace Jets

/-- Estimate the Taylor remainder along the segment from x to y. -/
theorem taylor_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : Differentiable ℝ f)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - (f x + fderiv ℝ f x (y-x) +
      fderiv ℝ (fderiv ℝ f) x (y-x) (y-x) / 2)| ≤ ε * ‖y-x‖ ^ 2 := by
  let D := fderiv ℝ f
  let A := fderiv ℝ D x
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (hd.hasFDerivAt.isLittleO.def hε)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,fun y hy => ?_⟩
  let v := y-x
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hnorm t ht).trans_lt (by rwa [dist_eq_norm] at hy)
  let g := fun t : ℝ => f (x + t • v) - t * D x v - t ^ 2 * A v v / 2
  let d := fun t : ℝ => (D (x + t • v) - D x - A (t • v)) v
  have hg (t) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
    have ht' : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hft : HasDerivAt (fun s : ℝ => f (x + s • v)) (D (x + t • v) v) t :=
      (hf _).hasFDerivAt.comp_hasDerivAt t ht'
    convert (hft.sub ((hasDerivAt_id' t).mul_const (D x v))).sub
        ((((hasDerivAt_id' t).pow 2).mul_const (A v v)).div_const 2) using 1
    simp only [d, sub_apply, map_smul, smul_apply,
      smul_eq_mul]
    ring
  have hbound (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖d t‖ ≤ ε * ‖v‖ ^ 2 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hd' := h (hseg t ht')
    simp only [add_sub_cancel_left] at hd'
    rw [sq, ← mul_assoc]
    exact ((D (x + t • v) - D x - A (t • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd'.trans
        (mul_le_mul_of_nonneg_left (hnorm t ht') hε.le)) (norm_nonneg _))
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hg t ht).hasDerivWithinAt) hbound
  have hub : |g 1 - g 0| ≤ ε * ‖v‖^2 := hdiff
  simp only [g, v, one_smul, zero_smul, add_sub_cancel, one_mul, zero_mul,
    one_pow, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, add_zero] at hub
  dsimp only [A, D] at hub
  rw [abs_le] at hub ⊢
  constructor <;> linarith [hub.1,hub.2]


variable {n : ℕ}
open Peano Obstacle

theorem trial_const (M : Point n →L[ℝ] Point n →L[ℝ] ℝ) (g : Point n →L[ℝ] ℝ)
    (c : ℝ) (x z : Point n) : hessian (trial M g c x) z = hessian (trial M g c x) x := by
  let w := fun y => M y y + g y + c
  have he : trial M g c x = fun y => w (y + -x) := by
    funext y; simp [trial,w,sub_eq_add_neg]
  have hw : fderiv ℝ w = fun y => (M + M.flip) y + g := by
    funext y
    unfold w
    rw [fderiv_add_const]
    exact ((M.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)).add g.hasFDerivAt).fderiv
  have hf : fderiv ℝ (trial M g c x) = fun y => fderiv ℝ w (y + -x) := by
    rw [he]
    funext y
    exact fderiv_comp_add_right (-x)
  unfold hessian
  simp only [hf, fderiv_comp_add_right, hw, fderiv_add_const,ContinuousLinearMap.fderiv]

end Jets

open Jets Peano Obstacle

theorem peano_at {n k : ℕ} {u : Point n → ℝ} {x : Point n}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hd : Differentiable ℝ u)
    (hd' : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hsub : ∀ φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
      Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x)
    (hsuper : ∀ φ, ContDiffAt ℝ 2 φ x → IsLocalMin (u-φ) x →
      Chain.Admissible k (hessian φ x) → F k φ x ≤ 1) :
    PeanoOne k u x := by
  let p := trial ((1/2 : ℝ) • fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ u x) (u x) x
  have hp : ContDiff ℝ 2 p := trial_smooth _ _ _ _
  have hconst : ∀ y, hessian p y = hessian p x := trial_const _ _ _ _
  have heq : p x = u x := by simp [p,trial]
  have herr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |u y - p y| ≤ ε * ‖y-x‖^2 := by
    filter_upwards [Jets.taylor_bound hd hd' hε] with y hy
    have he : p y = u x + fderiv ℝ u x (y-x) +
        fderiv ℝ (fderiv ℝ u) x (y-x) (y-x) / 2 := by
      simp only [p,trial,smul_apply,smul_eq_mul]
      ring
    rwa [he]
  have hshift (t : ℝ) (y : Point n) : shift x t y = t/2 * Quadratic.normSq (y-x) := by
    simp [shift,Quadratic.q,sub_eq_add_neg]
  have upper (t : ℝ) (ht : 0 < t) :
      Chain.Admissible k (hessian p x + t • 1) ∧ 1 ≤ sigma k (hessian p x + t • 1) := by
    have hm : IsLocalMax (u - (p + shift x t)) x := by
      change ∀ᶠ y in 𝓝 x, u y - (p y + shift x t y) ≤ u x - (p x + shift x t x)
      filter_upwards [herr (t/2) (by positivity)] with y hy
      rw [hshift t y,heq,shift_self]
      linarith [(abs_le.mp hy).2, mul_le_mul_of_nonneg_left (sq_le (y-x)) (half_pos ht).le]
    have h := hsub (p + shift x t) (hp.add (shift_smooth x t)).contDiffAt hm
    unfold F at h
    rwa [shift_hess hp.contDiffAt] at h
  have hcont (j : ℕ) : Continuous (fun t : ℝ => sigma j (hessian p x + t • 1)) :=
    (sigma_continuous j n).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hlim (j : ℕ) : Tendsto (fun t : ℝ => sigma j (hessian p x + t • 1)) (𝓝[>] 0)
      (𝓝 (sigma j (hessian p x))) := by
    simpa using ((hcont j).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ha : Chain.Admissible k (hessian p x) := by
    refine ⟨?_,fun j hj hjk => ?_⟩
    · ext i j
      exact (hp.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) _ _
    · apply ge_of_tendsto (hlim j)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (upper t ht).1.2 j hj hjk
  have hge : 1 ≤ sigma k (hessian p x) := by
    apply ge_of_tendsto (hlim k)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (upper t ht).2
  have hle : sigma k (hessian p x) ≤ 1 := by
    by_contra! hgt
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Icc 1 k, 0 < sigma j (hessian p x + t • 1) := by
      refine (eventually_all_finite (finite_Icc _ _)).mpr fun j hj => ?_
      apply continuousAt_const.eventually_lt (hcont j).continuousAt
      rw [zero_smul, add_zero]
      rcases hj.2.eq_or_lt with rfl | hlt
      · exact Reg.strict_lower_sigma hkn ha (zero_lt_one.trans hgt) hk le_rfl
      exact Reg.strict_lower_sigma hkn ha (zero_lt_one.trans hgt) hj.1 hlt.le
    have hstrict : ∀ᶠ t : ℝ in 𝓝 0, 1 < sigma k (hessian p x + t • 1) := by
      apply continuousAt_const.eventually_lt (hcont k).continuousAt
      rwa [zero_smul, add_zero]
    obtain ⟨t,ht,hj,he⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (hpos.and hstrict)).exists
    have hm : IsLocalMin (u - (p + shift x t)) x := by
      change ∀ᶠ y in 𝓝 x, u x - (p x + shift x t x) ≤ u y - (p y + shift x t y)
      filter_upwards [herr (-t/2) (half_pos (neg_pos.mpr ht))] with y hy
      rw [hshift t y,heq,shift_self]
      linarith [(abs_le.mp hy).1,
        mul_le_mul_of_nonneg_left (sq_le (y-x)) (half_pos (neg_pos.mpr ht)).le]
    have h := hsuper (p + shift x t) (hp.add (shift_smooth x t)).contDiffAt hm
    unfold F at h
    rw [shift_hess hp.contDiffAt] at h
    have hsym : (hessian p x).IsSymm := ha.1
    exact (not_lt.mpr (h ⟨hsym.add (Matrix.isSymm_one.smul _),
      fun j h₁ h₂ => (hj j ⟨h₁,h₂⟩).le⟩)) he
  refine ⟨p,hp,hconst,fun y => ?_,herr⟩
  unfold F
  rw [hconst y]
  exact ⟨ha.2,le_antisymm hle hge⟩

end Hessian.Verified
