import Hessian.Newton
import Hessian.MixedCone

/-! Newton tensors on the closed cone. The ordinary and polarized
properties below are consequences of the principal-minor definition. -/

open Matrix Hessian.MatrixPart
noncomputable section
namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k j : ℕ} {A : Matrix ι ι ℝ}
local notation "M" => Matrix ι ι ℝ

/-- The convention T₀ = I follows from the first variation of σ₁. -/
theorem tensor_zero (A : M) : tensor A 0 = 1 := by
  have he (C : M) : MatrixPart.sigma C (0+1) = C.trace :=
    Matrix.coeff_det_one_add_X_smul_one _
  apply polar_recover (q := fun p => newtonForm A p 0) (by simp)
  intro p
  rw [newtonForm_eq, he, he, trace_add, add_sub_cancel_left, one_mulVec]
  rfl

/-- The trace at every order, with the normalization of Section 2. -/
theorem trace (ha : Aᵀ = A) (j : ℕ) :
    (tensor A j).trace = ((Fintype.card ι : ℝ) - j) * MatrixPart.sigma A j :=
  Divergence.tensor_trace ha j

/-- The ordinary Newton tensor is positive semidefinite on the closed
cone. The index type is arbitrary. -/
theorem tensor_positive (hk : k ≤ Fintype.card ι) (hj : j < k)
    (ha : A ∈ closure {B | cone k B}) : (tensor A j).PosSemidef := by
  have ha' := (Sigma.closure_iff hk).mp ha
  let e := (Fintype.equivFin ι).symm
  have he : Chain.Admissible (j+1) (A.submatrix e e) := by
    refine ⟨by rw [transpose_submatrix, ha'.1], ?_⟩
    intro l h1 h2
    rw [Sigma.sigma_eq, Sigma.sigma_transport]
    exact ha'.2 l h1 (h2.trans hj)
  have hh : (tensor A j).IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i l
    rw [star_trivial]
    exact congrArg (fun C : M => C i l) (polar_symm (fun p => newtonForm A p j))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro p
  rw [star_trivial, tensor_form ha'.1, ← Sigma.form_transport A e, ← Sigma.newton_eq]
  exact (Sigma.newton_bounds _ j (hj.trans_le hk) he).1

/-- The trace bound used for the divergence term, specialized to Tⱼ. -/
theorem tensor_trace_bound (hk : k ≤ Fintype.card ι) (hj : j < k)
    (ha : A ∈ closure {B | cone k B}) (p : ι → ℝ) :
    (tensor A j *ᵥ p) ⬝ᵥ (tensor A j *ᵥ p) ≤
      ((Fintype.card ι : ℝ) - j) * MatrixPart.sigma A j * newtonForm A p j := by
  have hs := closure_symmetric ha
  rw [← trace hs, ← tensor_form hs]
  exact Divergence.psd_trace (tensor_positive hk hj ha) p

/-- An inhabitant of the precise tensor interface used by the descent. -/
def provedLaws (hk : k ≤ Fintype.card (Unit ⊕ ι)) (hj : 1 ≤ j) (hjk : j < k) :
    ClassicalBounds.TensorLaws ι k j :=
  laws (ConeAddition.mixed hk) hj hjk

end Hessian.Newton

