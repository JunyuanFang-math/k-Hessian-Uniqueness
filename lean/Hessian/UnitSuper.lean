import Hessian.UnitPaste
import Hessian.UnitStable
import Hessian.UnitContact
import Hessian.UnitQuadratic

/-! The lower viscosity test for a maximal admissible subsolution.
If the test has Hessian measure density greater than one, a small negative
diagonal perturbation remains strictly admissible. The perturbed test can
then be raised at the contact point while keeping its boundary below the
original subsolution on a small ball. -/
open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

private theorem decrease_diagonal (hkn : k ≤ N) {φ : Y → ℝ} {x : Y}
    (hφ : ContDiffAt ℝ 2 φ x) (ha : Chain.Admissible k (D2 φ x))
    (hgt : 1 < op k φ x) :
    ∃ t : ℝ, t < 0 ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y ∧
      Chain.Admissible k (D2 φ y + t • 1) ∧ 1 ≤ sigma k (D2 φ y + t • 1) := by
  have hs (j : ℕ) : Continuous (sigma j : Mat N → ℝ) := by
    simp_rw [funext (Sigma.sigma_eq j (n := N))]
    exact MatrixPart.continuous_sigma j
  have ht (j : ℕ) : Continuous (fun t : ℝ => sigma j (D2 φ x + t • 1)) :=
    (hs j).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Icc 1 k, 0 < sigma j (D2 φ x + t • 1) := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun j hj => ?_
    apply continuousAt_const.eventually_lt (ht j).continuousAt
    rw [zero_smul, add_zero]
    exact strict_lower_sigma hkn ha (zero_lt_one.trans hgt) hj.1 hj.2
  have hstrict : ∀ᶠ t : ℝ in 𝓝 0, 1 < sigma k (D2 φ x + t • 1) := by
    apply continuousAt_const.eventually_lt (ht k).continuousAt
    rw [zero_smul, add_zero]
    exact hgt
  obtain ⟨t,ht',hp,he⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (hpos.and hstrict)).exists
  have hc (j : ℕ) : ContinuousAt (fun y : Y => sigma j (D2 φ y + t • 1)) x :=
    (hs j).continuousAt.comp ((continuousAt_D2 hφ).add continuousAt_const)
  have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 k, 0 < sigma j (D2 φ y + t • 1) :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun j hj =>
      continuousAt_const.eventually_lt (hc j) (hp j hj)
  refine ⟨t,ht',?_⟩
  filter_upwards [hφ.eventually (by norm_num),hall,
    continuousAt_const.eventually_lt (hc k) he] with y hy hyj hye
  refine ⟨hy,⟨?_,fun j hj hjk => (hyj j ⟨hj,hjk⟩).le⟩,hye.le⟩
  have hsym : (D2 φ y).IsSymm := by
    ext i j
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  exact hsym.add (Matrix.isSymm_one.smul _)

/-- A maximal competitor is a viscosity supersolution. -/
theorem maximal_super (hk : 1 ≤ k) (hkn : k ≤ N) {f u : Y → ℝ}
    (hu : Competitor k f u)
    (hsup : ∀ w, Competitor k f w → ∀ x ∈ ball (0 : Y) 1, w x ≤ u x) : Super k u := by
  intro x hx φ hφ hm ha
  by_contra! hgt
  obtain ⟨t,ht,he⟩ := decrease_diagonal hkn hφ ha hgt
  have hmin : ∀ᶠ y in 𝓝 x, u x - φ x ≤ u y - φ y := hm
  obtain ⟨r,hr,hlocal⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).and (hmin.and he))
  let c := u x - φ x - t / 2 * (r^2 - 1)
  let w : Y → ℝ := fun y => (φ + bump x t) y + c
  have hc (y : Y) (hy : y ∈ closedBall x r) : ContDiffAt ℝ 2 w y :=
    ((hlocal hy).2.2.1.add (bump_smooth x t).contDiffAt).add contDiffAt_const
  have hw : ContinuousOn w (closedBall 0 1 ∩ closedBall x r) :=
    fun y hy => (hc y hy.2).continuousAt.continuousWithinAt
  have htest (y : Y) (_hy : y ∈ ball 0 1) (h : y ∈ ball x r) : TestAt k w y := by
    have hy := ball_subset_closedBall h
    obtain ⟨hφy,ha',hgt'⟩ := (hlocal hy).2.2
    have hD : D2 w y = D2 φ y + t • 1 := by
      rw [← perturb_D2 hφy x t]
      have heq : fderiv ℝ w = fderiv ℝ (φ + bump x t) := by
        funext z
        exact fderiv_add_const c
      unfold D2
      rw [heq]
    have hsub : Chain.Admissible k (D2 w y) ∧ 1 ≤ op k w y := by
      rw [op,hD]
      exact ⟨ha',hgt'⟩
    exact fun _ => upper_contact hk hkn (hc y hy) hsub
  have hb (y : Y) (_hy : y ∈ closedBall 0 1) (h : y ∈ sphere x r) : w y ≤ u y := by
    have hy := (hlocal (sphere_subset_closedBall h)).2.1
    have heq : ‖y - x‖ = r := by rw [← dist_eq_norm, mem_sphere.mp h]
    simp only [w,Pi.add_apply,bump,c,heq]
    linarith
  have hd (y : Y) (hy : y ∈ sphere 0 1) (h : y ∈ ball x r) : w y ≤ f y :=
    False.elim ((mem_ball.mp (hlocal (ball_subset_closedBall h)).1).ne (mem_sphere.mp hy))
  obtain ⟨v,hv,hvw⟩ := paste hr hu hw htest hb hd
  have hle := (hvw x (mem_ball_self hr)).trans (hsup v hv x hx)
  simp only [w,Pi.add_apply,bump,c,sub_self,norm_zero] at hle
  linarith [mul_neg_of_neg_of_pos ht (sq_pos_of_pos hr)]

end Hessian.Reg.Perron
