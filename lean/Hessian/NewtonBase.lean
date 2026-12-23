import Hessian.ClassicalBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The normalized first variation of the Newton tensor. -/
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open Hessian.MatrixPart Hessian.ClassicalBounds
noncomputable section
namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

omit [DecidableEq ι] in
def entry (a b : ι) : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A a b
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem coord (A : M) :
    A = ∑ a, ∑ b, A a b • vecMulVec (Pi.single a (1:ℝ)) (Pi.single b 1) := by
  ext i l
  simp [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_apply]

omit [DecidableEq ι] in
theorem matrix_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → M} {n : WithTop ℕ∞} (h : ∀ i l, ContDiff ℝ n (fun x => f x i l)) :
    ContDiff ℝ n f := by
  classical
  rw [show f = fun x => ∑ a, ∑ b, f x a b • vecMulVec (Pi.single a (1:ℝ)) (Pi.single b 1)
    from funext fun x => coord (f x)]
  exact ContDiff.sum fun i _ => ContDiff.sum fun l _ => (h i l).smul contDiff_const

theorem sigma_smooth (k : ℕ) : ContDiff ℝ 2 (fun A : M => MatrixPart.sigma A k) := by
  simp only [MatrixPart.sigma, pencil, coeff_det_one_add_X_smul_eq_sum_minors]
  simp only [det_apply']
  refine ContDiff.sum fun s _ => ContDiff.sum fun π _ => contDiff_const.mul ?_
  apply contDiff_prod
  intro i _
  exact (entry (π i).val i.val).contDiff

theorem form_smooth (p : ι → ℝ) (j : ℕ) :
    ContDiff ℝ 2 (fun A : M => newtonForm A p j) := by
  simp_rw [newtonForm_eq]
  exact ((sigma_smooth _).comp (contDiff_id.add contDiff_const)).sub (sigma_smooth _)

def component (j : ℕ) (i l : ι) (A : M) := tensor A j i l

theorem smooth (j : ℕ) (i l : ι) : ContDiff ℝ 2 (component j i l) := by
  unfold component tensor polar
  simp only [Matrix.of_apply]
  exact (((form_smooth _ _).sub (form_smooth _ _)).sub (form_smooth _ _)).div_const _

def DT (j : ℕ) (A : M) : M →ₗ[ℝ] M where
  toFun B := Matrix.of fun i l => fderiv ℝ (component j i l) A B
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem diff (j : ℕ) (A B : M) (i l : ι) :
    HasDerivAt (fun t : ℝ => tensor (A + t • B) j i l) (DT j A B i l) 0 :=
  ClassicalBounds.along ((smooth j i l).differentiable (by norm_num) A) B

theorem rank (j : ℕ) (A : M) (p : ι → ℝ) :
    DT j A (vecMulVec p p) = dTensor A p j := by
  ext i l
  exact (diff j A (vecMulVec p p) i l).deriv.symm

theorem homogeneous (j : ℕ) (A : M) (c : ℝ) (hc : c ≠ 0) :
    tensor (c • A) j = c^j • tensor A j := by
  have sig (B : M) : MatrixPart.sigma (c • B) (j+1) =
      c^(j+1) * MatrixPart.sigma B (j+1) := by
    simp only [MatrixPart.sigma, pencil, coeff_det_one_add_X_smul_eq_sum_minors, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul,
      Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
  have he (p : ι → ℝ) : newtonForm (c • A) p j = c^j * newtonForm A p j := by
    obtain ⟨d, hd⟩ := MatrixPart.sigma_affine A p (j+1)
    have ht := hd 1
    rw [one_smul, one_mul] at ht
    rw [newtonForm_eq, newtonForm_eq, ← show c • (A + c⁻¹ • vecMulVec p p) =
      c • A + vecMulVec p p by rw [smul_add, smul_inv_smul₀ hc], sig, sig, ht, hd, pow_succ]
    field_simp
    ring
  ext i l
  simp only [tensor, polar, Matrix.of_apply, he, Matrix.smul_apply, smul_eq_mul]
  ring

theorem diagonal (j : ℕ) (A : M) : DT j A A = (j:ℝ) • tensor A j := by
  ext i l
  have h : HasDerivAt (fun t : ℝ => (1+t)^j * tensor A j i l)
      ((j:ℝ) * tensor A j i l) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow j).mul_const (tensor A j i l))
  apply (diff j A A i l).unique
  apply h.congr_of_eventuallyEq
  filter_upwards [((hasDerivAt_id' (0:ℝ)).const_add 1).continuousAt.eventually_ne
    (show 1+(0:ℝ) ≠ 0 by norm_num)] with t ht
  rw [← show (1+t) • A = A + t • A by rw [add_smul, one_smul], homogeneous j A _ ht]
  rfl

def S (j : ℕ) (A : M) : M →ₗ[ℝ] M := (j:ℝ)⁻¹ • DT j A

theorem S_diag {j : ℕ} (hj : 1 ≤ j) (A : M) : S j A A = tensor A j := by
  have hn : (j:ℝ) ≠ 0 := by positivity
  rw [S, LinearMap.smul_apply, diagonal, inv_smul_smul₀ hn]

theorem S_rank {j : ℕ} (hj : 1 ≤ j) (A : M) (p : ι → ℝ) :
    (j:ℝ) • S j A (vecMulVec p p) = dTensor A p j := by
  have hn : (j:ℝ) ≠ 0 := by positivity
  rw [S, LinearMap.smul_apply, smul_inv_smul₀ hn, rank]

end Hessian.Newton

