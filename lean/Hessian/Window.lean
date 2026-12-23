import Hessian.RegZoom
import Hessian.Liouville

/-! Testing a Hessian graph on a ball. One may choose a different smooth
approximation for each compactly supported test. -/
open MeasureTheory Metric Set Filter Topology
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => Space ι

def window (k : ℕ) (x : Y) (r : ℝ) (p : Y → ℝ) : Prop :=
  ∀ y ∈ ball x r, ContDiffAt ℝ 2 p y ∧ Chain.Admissible k (D2 p y)

def onBall (k : ℕ) (x : Y) (r : ℝ) (f : Y → ℝ) (μ : Measure Y) : Prop :=
  ∀ s : ℝ, 0 < s → s < r →
  ∀ ψ : Y → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x s →
  ∀ ε : ℝ, 0 < ε →
  ∃ p : Y → ℝ, window k x s p ∧ IntegrableOn p (ball x s) volume ∧
    (∫ y in ball x s, |p y - f y|) < ε ∧
    |(∫ y, ψ y * op k p y) - ∫ y, ψ y ∂μ| < ε

end Hessian.Reg
