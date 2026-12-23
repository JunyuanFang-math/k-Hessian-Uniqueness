import ExistPeanoGrad
import Mathlib.Analysis.Calculus.Rademacher

/-! A globally semiconcave admissible subsolution has a Lipschitz gradient.
Only the trace condition from admissibility is used in the gradient estimate. -/
open MeasureTheory
noncomputable section
namespace Hessian.Verified

theorem differentiable_ae_grad {n k : ℕ} {u : Point n → ℝ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Continuous u)
    (hsemi : ∀ x h, u (x+h)+u (x-h)-2*u x ≤ C*‖h‖^2)
    (hsub : ∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
      Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x) :
    Differentiable ℝ u ∧ ∀ᵐ x ∂volume, DifferentiableAt ℝ (fderiv ℝ u) x := by
  obtain ⟨h,K,hK⟩ := Peano.lip_derivative (hk.trans hkn) hu hsemi
    (fun x φ hφ hm => (hsub x φ hφ hm).1.2 1 le_rfl hk)
  exact ⟨h,hK.ae_differentiableAt⟩

end Hessian.Verified
