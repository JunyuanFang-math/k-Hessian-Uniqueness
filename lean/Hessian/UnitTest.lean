import Hessian.UnitDirichlet
import Hessian.BallComparison

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- Viscosity subsolutions of the admissible branch of the unit equation. -/
def Sub (k : ℕ) (u : Y → ℝ) : Prop :=
  ∀ x ∈ ball (0 : Y) 1, ∀ φ : Y → ℝ, ContDiffAt ℝ 2 φ x → IsLocalMax (u - φ) x →
    Chain.Admissible k (D2 φ x) ∧ 1 ≤ op k φ x

/-- Lower tests are restricted to the admissible branch. -/
def Super (k : ℕ) (u : Y → ℝ) : Prop :=
  ∀ x ∈ ball (0 : Y) 1, ∀ φ : Y → ℝ, ContDiffAt ℝ 2 φ x → IsLocalMin (u - φ) x →
    Chain.Admissible k (D2 φ x) → op k φ x ≤ 1

def Competitor (k : ℕ) (f u : Y → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧ Sub k u ∧ ∀ x ∈ sphere (0 : Y) 1, u x ≤ f x

def envelope (k : ℕ) (f : Y → ℝ) (x : Y) : ℝ :=
  sSup {a : ℝ | ∃ u, Competitor k f u ∧ a = u x}

def Solution (k : ℕ) (f u : Y → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 1) ∧ Sub k u ∧ Super k u ∧ ∀ x ∈ sphere (0 : Y) 1, u x = f x

end Hessian.Reg.Perron
