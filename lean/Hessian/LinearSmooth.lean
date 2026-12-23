import Hessian.SmoothIBP
import Hessian.Sigma
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth maximum preserving a common lower bound for the Laplacians.
The product of the two positive differences is constant. Differentiating
this identity twice avoids differentiating the square root explicitly. -/
noncomputable section
namespace Hessian.LinearMax
open SmoothIBP
variable {n : ℕ} {f g : Point n → ℝ} {t : ℝ}

def join (t : ℝ) (a b : ℝ) : ℝ := (a + b + Real.sqrt ((a-b)^2 + t^2)) / 2

private theorem join_gt (ht : 0 < t) (a b : ℝ) : max a b < join t a b := by
  have h : |a-b| < Real.sqrt ((a-b)^2 + t^2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; exact lt_add_of_pos_right _ (sq_pos_of_pos ht))
  unfold join
  exact max_lt (by linarith [le_abs_self (a-b)]) (by linarith [neg_le_abs (a-b)])

theorem join_error (ht : 0 < t) (a b c d : ℝ) :
    |join t a b - max c d| ≤ |a-c| + |b-d| + t := by
  have he : |join t a b - max a b| ≤ t := by
    rw [abs_of_pos (sub_pos.mpr (join_gt ht a b))]
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ |a-b| + t ∧
        (a-b)^2 + t^2 ≤ (|a-b| + t)^2 from
      ⟨by positivity, by nlinarith [sq_abs (a-b),mul_nonneg (abs_nonneg (a-b)) ht.le]⟩)
    unfold join
    rcases le_total a b with hab|hab
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
      rw [max_eq_right hab]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
      rw [max_eq_left hab]
      linarith
  rw [add_comm _ t]
  apply (abs_sub_le _ (max a b) _).trans
  refine add_le_add he ((abs_sub_le _ (max c b) _).trans
    (add_le_add (abs_max_sub_max_le_abs a c b) ?_))
  rw [max_comm c b,max_comm c d]
  exact abs_max_sub_max_le_abs b d c

theorem join_smooth (ht : 0 < t) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun x => join t (f x) (g x)) := by
  have hs : ContDiff ℝ 2 (fun x => (f x - g x)^2 + t^2) :=
    ((hf.sub hg).pow 2).add contDiff_const
  exact ((hf.add hg).add (hs.sqrt fun x =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)).ne')).div_const _

private theorem laplace_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Point n) :
    F 1 (fun y => f y - g y) x = F 1 f x - F 1 g x := by
  have hd : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y :=
    funext fun y => fderiv_fun_sub (hf.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y)
  have hh : hessian (fun y => f y - g y) x = hessian f x - hessian g x := by
    have h1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have h2 := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    ext i j
    simp only [hessian,hd,fderiv_fun_sub h1 h2]
    rfl
  simp only [F,hh,Sigma.sigma_one,Matrix.trace_sub]

private theorem product_laplace (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {c : ℝ} (he : ∀ y, f y * g y = c) (x : Point n) (hf0 : 0 < f x) (hg0 : 0 < g x) :
    0 ≤ f x * F 1 g x + F 1 f x * g x := by
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  simp only [F,Sigma.sigma_one,Matrix.trace,Matrix.diag_apply,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have h (y) : f y * D i g y + D i f y * g y = 0 := by
    rw [← D_mul hf' hg']
    simp [D,he]
  have dh : D i (fun y => f y * D i g y) x + D i (fun y => D i f y * g y) x = 0 := by
    have h1 := (hf'.mul (smooth_D hg i)).differentiable one_ne_zero x
    have h2 := ((smooth_D hf i).mul hg').differentiable one_ne_zero x
    have h3 : D i (fun y => f y * D i g y + D i f y * g y) x = 0 := by
      simp only [h]
      simp [D]
    rw [D] at h3
    rw [fderiv_fun_add h1 h2] at h3
    exact h3
  rw [D_mul hf' (smooth_D hg i),D_mul (smooth_D hf i) hg',D_D hg,D_D hf] at dh
  have hn : D i f x * D i g x ≤ 0 := by
    apply le_of_mul_le_mul_left _ hf0
    rw [mul_zero]
    have h1 := congrArg (fun z => z * D i f x) (h x)
    linarith [mul_nonneg (sq_nonneg (D i f x)) hg0.le]
  linarith

theorem join_laplace (ht : 0 < t) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Point n) {a : ℝ} (h₁ : a ≤ F 1 f x) (h₂ : a ≤ F 1 g x) :
    a ≤ F 1 (fun y => join t (f y) (g y)) x := by
  let w (y) := join t (f y) (g y)
  have hw : ContDiff ℝ 2 w := join_smooth ht hf hg
  have he (y) : (w y - f y) * (w y - g y) = t^2/4 := by
    unfold w join
    linarith [Real.sq_sqrt (show 0 ≤ (f y - g y)^2 + t^2 by positivity)]
  obtain ⟨hfx,hgx⟩ := max_lt_iff.mp (join_gt ht (f x) (g x))
  have h₃ : 0 < w x - f x := sub_pos.mpr hfx
  have h₄ : 0 < w x - g x := sub_pos.mpr hgx
  have h := product_laplace (hw.sub hf) (hw.sub hg) he x h₃ h₄
  rw [laplace_sub hw hg,laplace_sub hw hf] at h
  change a ≤ F 1 w x
  apply le_of_mul_le_mul_left _ (add_pos h₃ h₄)
  linarith [mul_le_mul_of_nonneg_left h₂ h₃.le,mul_le_mul_of_nonneg_left h₁ h₄.le]

end Hessian.LinearMax
