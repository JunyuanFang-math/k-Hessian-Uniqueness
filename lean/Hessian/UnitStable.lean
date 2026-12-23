import Hessian.UnitTest
import Hessian.UnitBarrierShift

/-! Stability of the viscosity inequality under a pointwise supremum.
A small quadratic perturbation moves contact to a member of the family. -/
open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem continuousAt_D2 {φ : Y → ℝ} {x : Y} (hφ : ContDiffAt ℝ 2 φ x) :
    ContinuousAt (D2 φ) x := by
  have h := ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (h.clm_apply continuousAt_const).clm_apply continuousAt_const

omit [DecidableEq ι] in
def bump (a : Y) (t : ℝ) (z : Y) := t / 2 * (‖z - a‖^2 - 1)

omit [DecidableEq ι] in
theorem bump_smooth (a : Y) (t : ℝ) : ContDiff ℝ 2 (bump a t) := by
  have h : ContDiff ℝ 2 (fun z : Y => ‖z - a‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul (h.sub contDiff_const)

theorem perturb_D2 {φ : Y → ℝ} {x : Y} (hφ : ContDiffAt ℝ 2 φ x) (a : Y) (t : ℝ) :
    D2 (φ + bump a t) x = D2 φ x + t • 1 := by
  have hr : D2 (bump a t) x = t • 1 := by
    have e : bump a t = Zoom.change (-a) 1 1 0 (fun y => t / 2 * (‖y‖^2 - 1)) := by
      ext z
      simp [bump, Zoom.change, sub_eq_add_neg, add_comm]
    rw [e,change_D2,radial_D2]
    simp
  rw [←hr]
  have hq := (bump_smooth a t).contDiffAt (x := x)
  have he : fderiv ℝ (φ + bump a t) =ᶠ[𝓝 x] fderiv ℝ φ + fderiv ℝ (bump a t) := by
    filter_upwards [hφ.eventually (by norm_num), hq.eventually (by norm_num)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold D2
  rw [he.fderiv_eq, fderiv_add
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

private theorem stable_ineq {u : Y → ℝ}
    (ha : ∀ x ∈ ball (0 : Y) 1, ∀ a < u x, ∃ w : Y → ℝ,
      ContinuousOn w (closedBall 0 1) ∧ Sub k w ∧
      (∀ y ∈ ball (0 : Y) 1, w y ≤ u y) ∧ a < w x)
    {x : Y} (hx : x ∈ ball 0 1) {φ : Y → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hm : IsLocalMax (u - φ) x) (j : ℕ) (c : ℝ)
    (hbound : ∀ A : Mat N, Chain.Admissible k A → 1 ≤ sigma k A → c ≤ sigma j A) :
    c ≤ sigma j (D2 φ x) := by
  have hs : Continuous (sigma j : Mat N → ℝ) := by
    simp_rw [funext (Sigma.sigma_eq j (n := N))]
    exact MatrixPart.continuous_sigma j
  have hshift : Continuous (fun t : ℝ => sigma j (D2 φ x + t • 1)) :=
    hs.comp (continuous_const.add (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ => sigma j (D2 φ x + t • 1)) (𝓝[>] 0)
      (𝓝 (sigma j (D2 φ x))) := by
    simpa using (hshift.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hpos
  change 0 < t at hpos
  by_contra! hneg
  have hc : ContinuousAt (fun z : Y => sigma j (D2 φ z + t • 1)) x :=
    hs.continuousAt.comp ((continuousAt_D2 hφ).add continuousAt_const)
  have hlocal : ∀ᶠ z in 𝓝 x, z ∈ ball (0:Y) 1 ∧ ContDiffAt ℝ 2 φ z ∧
      (u - φ) z ≤ (u - φ) x ∧ sigma j (D2 φ z + t • 1) < c :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).and
      ((hφ.eventually (by norm_num)).and
        (Filter.Eventually.and hm (hc.eventually_lt continuousAt_const hneg)))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hlocal
  obtain ⟨w,hw,hsw,hle,hxw⟩ := ha x hx (u x - t / 2 * r^2)
    (sub_lt_self _ (by positivity))
  have hcφ : ContinuousOn φ (closedBall x r) :=
    fun z hz => (hr' hz).2.1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (closedBall x r) :=
    hw.mono (fun z hz => ball_subset_closedBall (hr' hz).1)
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ (hcw.sub
      (hcφ.add (bump_smooth x t).continuous.continuousOn))
  obtain ⟨hyb,hφy,hym,hbad⟩ := hr' hy
  have hy' : y ∈ ball x r := by
    rcases (mem_closedBall.mp hy).lt_or_eq with hlt|he
    · exact mem_ball.mpr hlt
    have hm' : (w - (φ + bump x t)) x ≤ (w - (φ + bump x t)) y :=
      hmax (mem_closedBall_self hr.le)
    rw [dist_eq_norm] at he
    simp only [Pi.sub_apply, Pi.add_apply, bump, sub_self, norm_zero, he] at hm' hym
    linarith [hle y hyb]
  have htest := hsw y hyb (φ + bump x t) (hφy.add (bump_smooth x t).contDiffAt)
    (hmax.isLocalMax (closedBall_mem_nhds_of_mem hy'))
  have hgood := hbound _ htest.1 htest.2
  rw [perturb_D2 hφy] at hgood
  exact hbad.not_ge hgood

/-- If the competitors approximate the upper envelope from below at each
interior point, the envelope satisfies the same viscosity inequalities. -/
theorem stable {u : Y → ℝ} (_hu : ContinuousOn u (closedBall 0 1))
    (ha : ∀ x ∈ ball (0 : Y) 1, ∀ a < u x, ∃ w : Y → ℝ,
      ContinuousOn w (closedBall 0 1) ∧ Sub k w ∧
      (∀ y ∈ ball (0 : Y) 1, w y ≤ u y) ∧ a < w x) : Sub k u := by
  intro x hx φ hφ hm
  refine ⟨⟨?_,fun j hj hjk => stable_ineq ha hx hφ hm j 0
    (fun _ hA _ => hA.2 j hj hjk)⟩,stable_ineq ha hx hφ hm k 1 (fun _ _ h => h)⟩
  ext i j
  exact hφ.isSymmSndFDerivAt (by norm_num) _ _

end Hessian.Reg.Perron
