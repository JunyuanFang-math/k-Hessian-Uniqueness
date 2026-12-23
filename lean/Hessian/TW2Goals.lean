import Hessian.Model

/-! Targets for Trudinger and Wang, Hessian measures II. Each definition
states a proposition to prove. No mathematical result is assumed here. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.TW2

variable {n : ℕ}

/-- First milestone. Work locally on each compact subset. -/
def Approximation (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ {u : FieldOn Ω}, Phi k u →
    (∀ᵐ x ∂dx Ω, u x ≠ ⊥) ∧
    (∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) ∧
    ∃ v, Approximates k u v

/-- Smooth approximation must determine a common measure for each u. -/
def GraphExists (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ {u : FieldOn Ω}, Phi k u → ∃ μ, HasHessian k u μ

/-- The two properties of the same operator required at the end. -/
def MeasureTheoryGoal (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∃ M : FieldOn Ω → Measure Ω,
    (∀ {u}, Phi k u → HasHessian k u (M u)) ∧
    (∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
      LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u))

/-- The intended open-domain form of the main target. -/
def Target : Prop :=
  ∀ {n k : ℕ} {Ω : Set (Point n)}, 1 ≤ k → k ≤ n → IsOpen Ω → MeasureTheoryGoal k Ω

end Hessian.TW2
