import Hessian.NewtonCancellation
import Hessian.NewtonPositive

/-! Vanishing divergence of the Hessian Newton tensors. -/
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open Hessian.MatrixPart Hessian.ClassicalBounds
noncomputable section
namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

/-- In coordinates adapted to p the quadratic form of DT(A)[p⊗p]
is unchanged when the argument is translated along p. -/
theorem rank_kernel_aux {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (ha : Aᵀ = A)
    (j : ℕ) (p : Unit ⊕ ι → ℝ) : dTensor A p (j+1) *ᵥ p = 0 := by
  obtain ⟨U, a, r, b, x, hu, _, hp, he⟩ := adapted A p ha
  let B := dTensor A p (j+1)
  have h (w : Unit ⊕ ι → ℝ) : (w+p) ⬝ᵥ (B *ᵥ (w+p)) = w ⬝ᵥ (B *ᵥ w) := by
    unfold B
    rw [dTensor_form ha, dTensor_form ha, ← rotate_lin hu, ← rotate_lin hu A p w,
      hp, he, linearized_arrow, linearized_arrow, mulVec_add, hp]
    simp [MatrixPart.axis]
  have hz : p ⬝ᵥ B *ᵥ p = 0 := by simpa using h 0
  have hs : B.IsHermitian := dTensor_hermitian _ _ _
  funext i
  let w : Unit ⊕ ι → ℝ := Pi.single i 1
  have hcomm : p ⬝ᵥ B *ᵥ w = w ⬝ᵥ B *ᵥ p := by
    simpa using hs.star_dotProduct_mulVec_comm p w
  have ht := h w
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm, hz] at ht
  have hzero : w ⬝ᵥ B *ᵥ p = 0 := by linarith only [ht]
  simpa [w,B] using hzero

theorem kernel {A : M} (ha : Aᵀ = A) (j : ℕ) (p : ι → ℝ) :
    DT j A (vecMulVec p p) *ᵥ p = 0 := by
  rw [rank]
  cases j with
  | zero =>
    have he (W : M) (v : ι → ℝ) : newtonForm W v 0 = v ⬝ᵥ v := by
      have h₁ (C : M) : MatrixPart.sigma C (0+1) = C.trace :=
        Matrix.coeff_det_one_add_X_smul_one _
      rw [newtonForm_eq, h₁, h₁, trace_add, add_sub_cancel_left]
      rfl
    have hd : dTensor A p 0 = 0 := by
      rw [dTensor_polar]
      ext i l
      simp only [polar, Matrix.of_apply, linearized_eq, he, sub_self, zero_div, Matrix.zero_apply]
    rw [hd, Matrix.zero_mulVec]
  | succ m =>
    by_cases hn : 0 < Fintype.card ι
    · let e := (Sigma.split hn).trans (Fintype.equivFin ι).symm
      have hs : (A.submatrix e e)ᵀ = A.submatrix e e := by rw [transpose_submatrix,ha]
      have hh := rank_kernel_aux hs m (p ∘ e)
      rw [Sigma.dTensor_transport, Sigma.mat_transport] at hh
      funext i
      obtain ⟨b,rfl⟩ := e.surjective i
      exact congrFun hh b
    · funext i
      exact (hn (Fintype.card_pos_iff.mpr ⟨i⟩)).elim

section Hessian
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : ι → X)
    {f : X → ℝ} (x : X)

def Hess (f : X → ℝ) (y : X) : M :=
  Matrix.of fun a b => fderiv ℝ (fderiv ℝ f) y (e a) (e b)

omit [DecidableEq ι] in
theorem Hess_smooth (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (Hess e f) := by
  apply matrix_smooth
  intro a b
  have h := (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (h.clm_apply contDiff_const).clm_apply contDiff_const

omit [Fintype ι] [DecidableEq ι] in
theorem Hess_symm (hf : ContDiff ℝ 3 f) : (Hess e f x)ᵀ = Hess e f x := by
  ext i l
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; norm_num) (e l) (e i)

omit [DecidableEq ι] in
theorem third (hf : ContDiff ℝ 3 f) (i a b : ι) :
    fderiv ℝ (Hess e f) x (e i) a b =
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (e i) (e a) (e b) := by
  let ev := entry a b
  have hd := (Hess_smooth e hf).differentiable one_ne_zero x
  have he : fderiv ℝ (Hess e f) x (e i) a b =
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y (e a) (e b)) x (e i) := by
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (e i))
      (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv).symm
  rw [he]
  have hs := (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd' := (hs.clm_apply (contDiff_const (c := e a))).differentiable one_ne_zero x
  rw [fderiv_clm_apply hd' (differentiableAt_const _),
    fderiv_clm_apply (hs.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp

omit [DecidableEq ι] in
theorem third₁ (hf : ContDiff ℝ 3 f) (i a b : ι) :
    fderiv ℝ (Hess e f) x (e i) a b = fderiv ℝ (Hess e f) x (e a) i b := by
  rw [third e x hf, third e x hf]
  exact congrArg (fun L : X →L[ℝ] ℝ => L (e b))
    ((hf.fderiv_right (m := 2) (by norm_num)).contDiffAt.isSymmSndFDerivAt
      (by simp) (e i) (e a))

omit [DecidableEq ι] in
theorem third₂ (hf : ContDiff ℝ 3 f) (i a b : ι) :
    fderiv ℝ (Hess e f) x (e i) a b = fderiv ℝ (Hess e f) x (e i) b a := by
  have hd := (Hess_smooth e hf).differentiable one_ne_zero x
  have he : (entry a b) ∘ (Hess e f) = (entry b a) ∘ (Hess e f) :=
    funext fun y => congrArg (fun Z => Z b a) (Hess_symm e y hf)
  have h1 := ((entry a b).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 := ((entry b a).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he] at h1
  exact congrArg (fun L : X →L[ℝ] ℝ => L (e i)) (h1.symm.trans h2)

theorem kill_div (j : ℕ) (l : ι) (hf : ContDiff ℝ 3 f) {A : M} (ha : Aᵀ = A) :
    ∑ i, DT j A (fderiv ℝ (Hess e f) x (e i)) i l = 0 := by
  let D : ι → M →ₗ[ℝ] ℝ := fun i => (entry i l).toLinearMap.comp (DT j A)
  refine contraction D (fun i => fderiv ℝ (Hess e f) x (e i)) ?_
    (third₁ e x hf) (third₂ e x hf)
  intro p
  have hs := (dt_symm j A (vecMulVec p p))
  have hsym := Matrix.isHermitian_iff_isSymm.mp hs
  have h (i : ι) : p i * D i (vecMulVec p p) =
      DT j A (vecMulVec p p) l i * p i := by
    rw [mul_comm, hsym.apply i l]
    rfl
  simp_rw [h]
  exact congrFun (kernel ha j p) l

theorem div (j : ℕ) (hf : ContDiff ℝ 3 f) (l : ι) :
    ∑ i, fderiv ℝ (fun y => tensor (Hess e f y) j i l) x (e i) = 0 := by
  refine Eq.trans ?_ (kill_div e x j l hf (Hess_symm e x hf))
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L : X →L[ℝ] ℝ => L (e i))
    (fderiv_comp x ((smooth j i l).differentiable (by norm_num) (Hess e f x))
      ((Hess_smooth e hf).differentiable one_ne_zero x))

end Hessian

theorem div_fin {n : ℕ} (j : ℕ) {f : Point n → ℝ} (hf : ContDiff ℝ 3 f) (x : Point n)
    (l : Fin n) : ∑ i, fderiv ℝ (fun y => tensor (hessian f y) j i l) x (Pi.single i 1) = 0 :=
  div (fun i => Pi.single i 1) x j hf l

end Hessian.Newton
