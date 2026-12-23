import ExistPeanoSupport

/-! A concave function has affine upper supports. If two supporting slopes
are too far apart, a negative rank-one quadratic can be inserted between
the two planes. The resulting upper test has negative Laplacian. -/
open Set Filter Metric Topology
noncomputable section
namespace Hessian.Verified.Peano
variable {n : ℕ}
local notation "X" => Point n
local notation "L" => Point n →L[ℝ] ℝ
local notation "H" => Point n →L[ℝ] Point n →L[ℝ] ℝ

def squares (p : L) : ℝ := ∑ i : Fin n, (p (Pi.single i 1))^2

theorem sq_bound (p : L) : ‖p‖^2 ≤ (n:ℝ)^2 * squares p := by
  have hp : 0 ≤ squares p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖p‖ ≤ (n:ℝ) * Real.sqrt (squares p) := by
    apply p.opNorm_le_bound (by positivity)
    intro x
    have hx : x = ∑ i : Fin n, (x i) • (Pi.single i (1:ℝ) : X) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      ‖p x‖ = ‖∑ i : Fin n, x i • p (Pi.single i 1)‖ := by
        conv => lhs; rw [hx,map_sum]
        simp_rw [map_smul]
      _ ≤ ∑ i : Fin n, ‖x i • p (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, Real.sqrt (squares p) * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        refine mul_le_mul ?_ (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun j => (p (Pi.single j 1))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      _ = (n:ℝ) * Real.sqrt (squares p) * ‖x‖ := by simp [mul_assoc]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rwa [mul_pow,Real.sq_sqrt hp] at hsq

def trial (M : H) (g : L) (c : ℝ) (x z : X) : ℝ :=
  M (z-x) (z-x) + g (z-x) + c

theorem trial_smooth (M : H) (g : L) (c : ℝ) (x : X) :
    ContDiff ℝ 2 (trial M g c x) := by
  have h : ContDiff ℝ 2 (fun z => z-x) := contDiff_id.sub contDiff_const
  exact (((M.contDiff.comp h).clm_apply h).add (g.contDiff.comp h)).add contDiff_const

theorem trial_diag (M : H) (g : L) (c : ℝ) (x z : X) (i : Fin n) :
    hessian (trial M g c x) z i i = 2 * M (Pi.single i 1) (Pi.single i 1) := by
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
  rw [hessian,hf, fderiv_comp_add_right, hw,fderiv_add_const,ContinuousLinearMap.fderiv]
  simp [two_mul]

def form (A t : ℝ) (p : L) : H := (A+1) • B n - t • (p.smulRight p)

theorem trace_trial (A t : ℝ) (p g : L) (c : ℝ) (x z : X) :
    sigma 1 (hessian (trial (form A t p) g c x) z) =
      2 * ((n:ℝ)*(A+1) - t*squares p) := by
  have hq (i : Fin n) : B n (Pi.single i 1) (Pi.single i 1) = 1 := by
    change Q (Pi.single i 1) = 1
    simp [Q_sum,Pi.single_apply]
  rw [Sigma.sigma_one,Matrix.trace]
  simp only [Matrix.diag_apply,trial_diag,form,sub_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul,hq,mul_one]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [squares,sq,mul_add]

def slope (A : ℝ) (x : X) (g p : L) : L :=
  A • ((B n + (B n).flip) x) + g + (1/2:ℝ) • p

theorem trial_eq (A t : ℝ) (p g : L) (d a : ℝ) (x z : X) :
    trial (form A t p) (slope A x g p) (a+d/2) x z =
    A*Q z + (a-A*Q x) + g (z-x) + (d+p (z-x))/2 + Q (z-x) - t*(p (z-x))^2 := by
  simp only [trial,form,slope,Q,add_apply,sub_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smulRight_apply,map_sub]
  ring

end Hessian.Verified.Peano
