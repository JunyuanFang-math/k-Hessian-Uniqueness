import Hessian.NewtonDiv

/-! The polarized Newton tensor used in Lemma 3.3. Differentiating the
linear contraction identity along an arbitrary symmetric matrix proves the
mixed divergence identity, without any admissibility assumption. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open Hessian.MatrixPart Hessian.ClassicalBounds
noncomputable section
namespace Hessian.Newton

section Mixed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ι → X) {f g : X → ℝ}

section General
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Y → ℝ}
    {u v : X → Y}

theorem eval_smooth (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun x => fderiv ℝ F (u x) (v x)) :=
  (((hF.fderiv_right (m := 1) (by norm_num)).comp hu).clm_apply hv)

theorem eval_along (hF : ContDiff ℝ 2 F) (A B C : Y) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (A + t • B) C)
      (fderiv ℝ (fderiv ℝ F) A B C) 0 := by
  have he := ClassicalBounds.along
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero A) B
  simpa using he.clm_apply (hasDerivAt_const (0:ℝ) C)

theorem eval_diff (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (x d : X) (c : ℝ) :
    fderiv ℝ (fun y => c * fderiv ℝ F (u y) (v y)) x d =
    c * (fderiv ℝ F (u x) (fderiv ℝ v x d) +
      fderiv ℝ (fderiv ℝ F) (u x) (v x) (fderiv ℝ u x d)) := by
  let L := fderiv ℝ F
  have hL := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (u x)
  have hc : DifferentiableAt ℝ (L ∘ u) x := hL.comp x (hu.differentiable one_ne_zero x)
  have h := hv.differentiable one_ne_zero x
  change fderiv ℝ (fun y => c * (L ∘ u) y (v y)) x d = _
  rw [fderiv_const_mul (hc.clm_apply h), fderiv_clm_apply hc h,
    fderiv_comp x hL (hu.differentiable one_ne_zero x)]
  change c * (L (u x) (fderiv ℝ v x d) + fderiv ℝ L (u x) (fderiv ℝ u x d) (v x)) = _
  have hs := hF.contDiffAt (x := u x) |>.isSymmSndFDerivAt (by simp)
  rw [show fderiv ℝ L (u x) (fderiv ℝ u x d) (v x) =
    fderiv ℝ L (u x) (v x) (fderiv ℝ u x d) from hs _ _]

end General

theorem mixed_smooth (j : ℕ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (i l : ι) :
    ContDiff ℝ 1 (fun x => S j (Hess e f x) (Hess e g x) i l) := by
  change ContDiff ℝ 1 (fun x => (j:ℝ)⁻¹ * fderiv ℝ (component j i l) (Hess e f x) (Hess e g x))
  exact contDiff_const.mul (eval_smooth (smooth j i l) (Hess_smooth e hf) (Hess_smooth e hg))

def DD (j : ℕ) (i l : ι) (A B C : M) := fderiv ℝ (fderiv ℝ (component j i l)) A B C

theorem mixed_contraction (x : X) (j : ℕ) (l : ι) (hf : ContDiff ℝ 3 f)
    {A B : M} (ha : Aᵀ = A) (hb : Bᵀ = B) :
    ∑ i, DD j i l A B (fderiv ℝ (Hess e f) x (e i)) = 0 := by
  let h (i : ι) := fderiv ℝ (Hess e f) x (e i)
  have hd : HasDerivAt (fun t : ℝ => ∑ i, DT j (A + t • B) (h i) i l)
      (∑ i, DD j i l A B (h i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    exact eval_along (smooth j i l) A B (h i)
  have he (t : ℝ) : ∑ i, DT j (A + t • B) (h i) i l = 0 :=
    kill_div e x j l hf (by rw [transpose_add, transpose_smul, ha, hb])
  rw [funext he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem d_mixed (x : X) (j : ℕ) (i l : ι) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) :
    fderiv ℝ (fun y => S j (Hess e f y) (Hess e g y) i l) x (e i) =
    (j:ℝ)⁻¹ * (DT j (Hess e f x) (fderiv ℝ (Hess e g) x (e i)) i l +
    DD j i l (Hess e f x) (Hess e g x) (fderiv ℝ (Hess e f) x (e i))) := by
  exact eval_diff (smooth j i l) (Hess_smooth e hf) (Hess_smooth e hg) x (e i) (j:ℝ)⁻¹

theorem mixed_div (j : ℕ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : X) :
    Divergence.columnDiv e (fun i l y => S j (Hess e f y) (Hess e g y) i l) x = 0 := by
  funext l
  unfold Divergence.columnDiv
  simp_rw [d_mixed e x j _ _ hf hg, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [kill_div e x j l hg (Hess_symm e x hf),
    mixed_contraction e x j l hf (Hess_symm e x hf) (Hess_symm e x hg)]
  simp

end Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- The five tensor properties for Section 3 follow from the same scalar
superadditivity proved in MixedCone. -/
def laws {j k : ℕ} (mix : Chain.MixedPositivity N k) (hj : 1 ≤ j) (hjk : j < k) :
    TensorLaws ι k j where
  S := S j
  diag A _ := S_diag hj A
  rank A _ p := S_rank hj A p
  pos _ _ ha hb := positive mix hjk ha hb
  smooth _ _ hf hg := mixed_smooth ClassicalBounds.axis j hf.1 hg.1
  div _ _ hf hg := mixed_div ClassicalBounds.axis j hf.1 hg.1

end Hessian.Newton
