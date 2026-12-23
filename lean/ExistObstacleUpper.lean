import ExistObstacleBase

/-! At an upper contact the test dominates a lower support. A strict
quadratic perturbation transfers the test from the envelope to a competitor. -/
open Filter Topology Set Metric
noncomputable section
namespace Hessian.Verified.Obstacle
variable {n k : ℕ} {O b u v : Point n → ℝ}

/- The coordinate contact calculation from Hessian.TW10. -/
private theorem hessian_sub {x : Point n} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) : hessian (u-v) x = hessian u x - hessian v x := by
  have hd : fderiv ℝ (u-v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold hessian
  rw [hd.fderiv_eq, fderiv_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

/-- At a local minimum, subtracting the attained value produces a smooth
upper test for the zero function. -/
private theorem at_min {g : Point n → ℝ} {x : Point n}
    (hg : ContDiffAt ℝ 2 g x) (hm : IsLocalMin g x) :
    Chain.Admissible k (hessian g x) := by
  have he : hessian (fun y => g y - g x) x = hessian g x := by
    have hf : fderiv ℝ (fun y => g y - g x) = fderiv ℝ g :=
      funext fun _ => fderiv_sub_const _
    unfold hessian
    rw [hf]
  refine ⟨?_,?_⟩
  · ext i j
    exact hg.isSymmSndFDerivAt (by simp) _ _
  rw [← he]
  apply Approx.test_smooth (Locality.zero_admissible isOpen_univ)
    (x := (⟨x,mem_univ x⟩ : (univ : Set (Point n)))) (hg.sub contDiffAt_const)
  · simp
  · have h : ∀ᶠ y in 𝓝 x, g x ≤ g y := hm
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hy)

theorem Support.upper (hk : 1 ≤ k) (hkn : k ≤ n) {x : Point n}
    (hu : Support k u x) (hv : ContDiffAt ℝ 2 v x) (hm : IsLocalMax (u-v) x) :
    UnitCone k (hessian v x) := by
  obtain ⟨p,hp,ha,he,hp'⟩ := hu
  have hmin : IsLocalMin (v-p) x := by
    have h : ∀ᶠ y in 𝓝 x, u y - v y ≤ u x - v x := hm
    change ∀ᶠ y in 𝓝 x, v x - p x ≤ v y - p y
    filter_upwards [h,hp'] with y hy hy'
    linarith
  have hd : Chain.Admissible k (hessian (v-p) x) := at_min (hv.sub hp) hmin
  rw [hessian_sub hv hp] at hd
  have hmix := ConeAddition.mixed hkn
  have had := ha.1.add hd hmix
  have hs := hmix _ _ ha.1 hd k hk le_rfl
  rw [add_sub_cancel] at had hs
  exact ⟨had, ha.2.trans ((le_add_of_nonneg_right (hd.2 k hk le_rfl)).trans hs)⟩

theorem continuous_hess {x : Point n} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (hessian u) x := by
  have h := ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (h.clm_apply continuousAt_const).clm_apply continuousAt_const

def shift (a : Point n) (t : ℝ) (z : Point n) := Quadratic.q (t/2) 0 (z+ -a)

theorem shift_smooth (a : Point n) (t : ℝ) : ContDiff ℝ 2 (shift a t) :=
  (Quadratic.smooth _ _).comp (contDiff_id.add contDiff_const)

theorem shift_hess {x : Point n} (hu : ContDiffAt ℝ 2 u x) (a : Point n) (t : ℝ) :
    hessian (u + shift a t) x = hessian u x + t • 1 := by
  rw [hess_add hu (shift_smooth a t).contDiffAt]
  unfold shift
  rw [hess_tr,Quadratic.matrix,show 2 * (t/2) = t by ring]

theorem shift_self (x : Point n) (t : ℝ) : shift x t x = 0 := by
  simp [shift,Quadratic.q,Quadratic.normSq]

theorem sq_le (x : Point n) : ‖x‖^2 ≤ Quadratic.normSq x := by
  have hn : 0 ≤ Quadratic.normSq x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) hn,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hn,Real.norm_eq_abs,sq_abs,sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem sigma_continuous (j n : ℕ) : Continuous (sigma j : Mat n → ℝ) := by
  simp_rw [funext (Sigma.sigma_eq j (n := n))]
  exact MatrixPart.continuous_sigma j

private theorem stable_ineq (hk : 1 ≤ k) (hkn : k ≤ n) (hb : Competitor k O b)
    {x : Point n} {φ : Point n → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hm : IsLocalMax (roof k O - φ) x) (j : ℕ) (c : ℝ)
    (hbound : ∀ A : Mat n, UnitCone k A → c ≤ sigma j A) :
    c ≤ sigma j (hessian φ x) := by
  have hs := sigma_continuous j n
  have hshift : Continuous (fun t : ℝ => sigma j (hessian φ x + t • 1)) :=
    hs.comp (continuous_const.add (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ => sigma j (hessian φ x + t • 1)) (𝓝[>] 0)
      (𝓝 (sigma j (hessian φ x))) := by
    simpa using (hshift.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hpos
  change 0 < t at hpos
  by_contra! hneg
  have hc : ContinuousAt (fun z : Point n => sigma j (hessian φ z + t • 1)) x :=
    hs.continuousAt.comp ((continuous_hess hφ).add continuousAt_const)
  have hlocal : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 φ z ∧
      (roof k O - φ) z ≤ (roof k O - φ) x ∧ sigma j (hessian φ z + t • 1) < c :=
    (hφ.eventually (by norm_num)).and
      (Filter.Eventually.and hm (hc.eventually_lt continuousAt_const hneg))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hlocal
  obtain ⟨w,hw,hxw⟩ := near hb x (roof k O x - t / 2 * r^2)
    (sub_lt_self _ (by positivity))
  have hcφ : ContinuousOn φ (closedBall x r) :=
    fun z hz => (hr' hz).1.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ (hw.cont.continuousOn.sub
      (hcφ.add (shift_smooth x t).continuous.continuousOn))
  obtain ⟨hφy,hym,hbad⟩ := hr' hy
  have hy' : y ∈ ball x r := by
    rcases (mem_closedBall.mp hy).lt_or_eq with hlt|he
    · exact mem_ball.mpr hlt
    have hm' : (w - (φ + shift x t)) x ≤ (w - (φ + shift x t)) y :=
      hmax (mem_closedBall_self hr.le)
    rw [dist_eq_norm,sub_eq_add_neg] at he
    have hsq := sq_le (y+ -x)
    rw [he] at hsq
    simp only [Pi.sub_apply, Pi.add_apply, shift_self] at hm' hym
    unfold shift Quadratic.q at hm'
    linarith [hw.below y,mul_le_mul_of_nonneg_left hsq hpos.le]
  have htest := (hw.touch y).upper hk hkn (hφy.add (shift_smooth x t).contDiffAt)
    (hmax.isLocalMax (closedBall_mem_nhds_of_mem hy'))
  have hgood := hbound _ htest
  change c ≤ sigma j (hessian (φ + shift x t) y) at hgood
  rw [shift_hess hφy] at hgood
  exact hbad.not_ge hgood

theorem upper (hk : 1 ≤ k) (hkn : k ≤ n) (hb : Competitor k O b)
    (x : Point n) (φ : Point n → ℝ) (hφ : ContDiffAt ℝ 2 φ x)
    (hm : IsLocalMax (roof k O - φ) x) :
    Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x := by
  refine ⟨⟨?_,fun j hj hjk => stable_ineq hk hkn hb hφ hm j 0
    (fun _ hA => hA.1.2 j hj hjk)⟩,stable_ineq hk hkn hb hφ hm k 1 (fun _ h => h.2)⟩
  ext i j
  exact hφ.isSymmSndFDerivAt (by norm_num) _ _

end Hessian.Verified.Obstacle
