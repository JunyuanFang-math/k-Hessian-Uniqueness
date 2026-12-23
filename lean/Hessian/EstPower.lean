import Hessian.EstNorm
import Hessian.EstCutoff

/-! Regularized powers of the Euclidean gradient, with arbitrary real exponents. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

def gs (ε : ℝ) (u : FieldFn n) (x : Space n) : ℝ := ε + ‖fderiv ℝ u x‖ ^ 2

def gp (ε p : ℝ) (u : FieldFn n) (x : Space n) : ℝ := gs ε u x ^ (p/2)

lemma gs_pos (he : 0 < ε) (u : FieldFn n) (x) : 0 < gs ε u x :=
  add_pos_of_pos_of_nonneg he (sq_nonneg _)

lemma gp_pos (he : 0 < ε) (p : ℝ) (u : FieldFn n) (x) : 0 < gp ε p u x :=
  Real.rpow_pos_of_pos (gs_pos he u x) _

lemma gp_add (he : 0 < ε) (p q : ℝ) (u : FieldFn n) (x) :
    gp ε (p+q) u x = gp ε p u x * gp ε q u x := by
  rw [gp, add_div, Real.rpow_add (gs_pos he u x)]
  rfl

lemma gp_two (ε : ℝ) (u : FieldFn n) (x) : gp ε 2 u x = gs ε u x := by
  simp [gp]

lemma dir_gp (he : 0 < ε) (u : FieldFn n) (x) (i : Fin n) :
    |dir (basisVec i) u x| ≤ gp ε 1 u x := by
  refine (dir_bound u x i).trans ?_
  have h := gp_add he 1 1 u x
  rw [one_add_one_eq_two, gp_two] at h
  nlinarith [show ‖fderiv ℝ u x‖^2 ≤ gs ε u x from le_add_of_nonneg_left he.le, gp_pos he 1 u x]

lemma gs_sum (ε : ℝ) (u : FieldFn n) :
    gs ε u = fun x => ε + ∑ i, (dir (basisVec i) u x)^2 := by
  funext x
  rw [gs,grad_norm_sq]

lemma gs_cd (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (ε : ℝ) :
    ContDiffOn ℝ 1 (gs ε u) U := by
  rw [gs_sum]
  exact contDiffOn_const.add (ContDiffOn.sum fun i _ => (dir_cd hU hu (basisVec i)).pow 2)

lemma gp_cd (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (he : 0 < ε) (p : ℝ) :
    ContDiffOn ℝ 1 (gp ε p u) U :=
  (gs_cd hU hu ε).rpow contDiffOn_const (fun x _ => (gs_pos he u x).ne')

lemma dir_gs (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x} (hx : x ∈ U)
    (ε : ℝ) (i : Fin n) :
    dir (basisVec i) (gs ε u) x =
      2 * ∑ j, hess u x i j * dir (basisVec j) u x := by
  have hd (j : Fin n) := ((dir_cd hU hu (basisVec j)).differentiableOn
    one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [gs_sum, dir, fderiv_const_add, fderiv_fun_sum
    (A := fun j (y : Space n) => (dir (basisVec j) u y)^2)
    (fun j _ => (hd j).pow 2), sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [((hd j).hasFDerivAt.pow 2).fderiv, ← dir_dir hU hu hx]
  simp only [smul_apply, smul_eq_mul, dir]
  norm_num
  ring

lemma dir_power (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x} (hx : x ∈ U)
    (he : 0 < ε) (p : ℝ) (i : Fin n) :
    dir (basisVec i) (gp ε p u) x =
      p * gp ε p u x / gs ε u x * ∑ j, hess u x i j * dir (basisVec j) u x := by
  have hd := ((gs_cd hU hu ε).differentiableOn one_ne_zero x hx).differentiableAt
    (hU.mem_nhds hx)
  have h := (gs_pos he u x).ne'
  rw [dir, show gp ε p u = (fun z => gs ε u z ^ (p/2)) from rfl,
    (hd.hasFDerivAt.rpow_const (.inl h)).fderiv, smul_apply, smul_eq_mul,
    Real.rpow_sub_one h]
  rw [show fderiv ℝ (gs ε u) x (basisVec i) = _ from dir_gs hU hu hx ε i]
  ring

end TW2
