import Hessian.EstForm
import Hessian.EstMix
import Hessian.EstFlux
import Hessian.EstShift

/-! Linearized product rules at the maximum of the Bernstein test. -/
open Set Filter Topology Metric Matrix TW2
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Gradient
open MatrixPart
variable {n : ℕ} {x a : Space n} {U : Set (Space n)} {f g d : FieldFn n}

theorem dir_mul_at (e : Space n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dir e (f*g) x = dir e f x * g x + f x * dir e g x := by
  simp only [dir, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem hess_mul (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hx : x ∈ U) (i l : Fin n) :
    hess (f*g) x i l =
      hess f x i l * g x + dir (basisVec l) f x * dir (basisVec i) g x +
      (dir (basisVec i) f x * dir (basisVec l) g x + f x * hess g x i l) := by
  have diff {w : FieldFn n} (h : ContDiffOn ℝ 2 w U) {y} (hy : y ∈ U) :=
    (h.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hd {w : FieldFn n} (h : ContDiffOn ℝ 2 w U) :=
    ((dir_cd ho h (basisVec l)).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero
  have he : dir (basisVec l) (f*g) =ᶠ[𝓝 x]
      dir (basisVec l) f * g + f * dir (basisVec l) g := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact dir_mul_at _ (diff hf hy) (diff hg hy)
  rw [← dir_dir ho (u := f*g) (hf.mul hg) hx i l]
  have hadd : dir (basisVec i) (dir (basisVec l) (f*g)) x =
      dir (basisVec i) (dir (basisVec l) f * g) x +
      dir (basisVec i) (f * dir (basisVec l) g) x := by
    rw [dir,he.fderiv_eq,fderiv_add ((hd hf).mul (diff hg hx)) ((diff hf hx).mul (hd hg))]
    rfl
  rw [hadd,dir_mul_at _ (hd hf) (diff hg hx),dir_mul_at _ (diff hf hx) (hd hg),
    dir_dir ho hf hx,dir_dir ho hg hx]

theorem tap_test (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hd : ContDiffOn ℝ 2 d U) (hx : x ∈ U) (j : ℕ) (A : Hessian.Mat n) (b : ℝ) :
    tap j A (hess (g*d + b • (f*f)) x) =
    d x * tap j A (hess g x) + g x * tap j A (hess d x) +
    pairing j A d g x + pairing j A g d x +
    2*b * (f x * tap j A (hess f x) + pairing j A f f x) := by
  rw [hess_add ho (u := g*d) (v := b • (f*f)) (hg.mul hd) ((hf.mul hf).const_smul b) hx,
    hess_smul ho (u := f*f) (hf.mul hf) hx]
  simp only [tap, pairing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hess_mul ho hg hd hx, hess_mul ho hf hf hx]
  ring

theorem stationary (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hd : ContDiffOn ℝ 2 d U) (hx : x ∈ U) {b : ℝ}
    (hm : IsLocalMax (g*d + b • (f*f)) x) (e : Space n) :
    dir e g x * d x + g x * dir e d x + 2*b*f x*dir e f x = 0 := by
  have diff {w : FieldFn n} (h : ContDiffOn ℝ 2 w U) :=
    (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have he := congrArg (fun L : Space n →L[ℝ] ℝ => L e) hm.fderiv_eq_zero
  change fderiv ℝ (g*d + b • (f*f)) x e = 0 at he
  rw [fderiv_add (f := g*d) (g := b • (f*f)) (diff (hg.mul hd)) (diff ((hf.mul hf).const_smul b)),
    fderiv_const_smul (f := f*f) (diff (hf.mul hf)) b] at he
  change dir e (g*d) x + b * dir e (f*f) x = 0 at he
  rw [dir_mul_at _ (diff hg) (diff hd), dir_mul_at _ (diff hf) (diff hf)] at he
  linarith

end Hessian.Gradient
