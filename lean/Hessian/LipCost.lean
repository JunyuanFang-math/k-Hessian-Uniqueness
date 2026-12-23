import Hessian.UnitTest

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/- Weight and penalty for the interior Lipschitz estimate. Here M includes
the dimensional multiplier. -/
omit [DecidableEq ι] in
def chi (R : ℝ) (x : Y) : ℝ := 1 - ‖x‖^2 / R^2

omit [DecidableEq ι] in
def weight (R M : ℝ) (x : Y) : ℝ := M / R / chi R x ^ (N+2)

omit [DecidableEq ι] in
def bend (R M J : ℝ) (x : Y) : ℝ := J * weight R M x / (R * chi R x)

omit [DecidableEq ι] in
def cost (R M J : ℝ) (x : Y) (d : ℝ) : ℝ :=
  max (weight R M x * d / 2) (weight R M x * d - bend R M J x * d ^ 2)

omit [DecidableEq ι] in
def roof (R M J : ℝ) (h : Y → ℝ) (x : Y) : ℝ :=
  sSup ((fun y => h y - cost R M J x (dist y x)) '' closedBall (0 : Y) (2*R))

end Hessian.Reg.Perron
