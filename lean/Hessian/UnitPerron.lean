import Hessian.UnitTranslate
import Hessian.UnitBounds
import Hessian.UnitSuper
import Hessian.UnitClassical
import Hessian.UnitQuadratic

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

open scoped NNReal

theorem Bounds.sub {f l b : Y → ℝ} {C : ℝ≥0} (h : Bounds k f l b C) :
    Sub k (envelope k f) := by
  apply stable h.lipschitz.continuousOn
  intro x hx a ha
  by_contra hn
  refine ha.not_ge (h.least x a ?_)
  intro w hw
  by_contra! hgt
  exact hn ⟨w,hw.1,hw.2.1,fun y hy => h.le hw y (ball_subset_closedBall hy),hgt⟩

/-- The envelope is a Lipschitz viscosity solution for all smooth boundary values. -/
theorem dirichlet (hk : 1 ≤ k) (hkn : k ≤ N) {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) :
    Solution k f (envelope k f) ∧
    (∃ C, LipschitzOnWith C (envelope k f) (closedBall 0 1)) ∧
    ∀ w, Competitor k f w → ∀ x ∈ closedBall (0 : Y) 1, w x ≤ envelope k f x := by
  obtain ⟨l,b,hl,ht,hb,C,hcl,hcb⟩ := barriers hk hkn hf
  have h : Bounds k f l b C := ⟨hl,ht,hb,hcl,hcb⟩
  have hu : Competitor k f (envelope k f) :=
    ⟨h.lipschitz.continuousOn,h.sub,fun x hx => (h.trace_eq _ hx).le⟩
  have hs := maximal_super hk hkn hu (fun _ hw x hx => h.le hw x (ball_subset_closedBall hx))
  exact ⟨⟨hu.1,hu.2.1,hs,h.trace_eq⟩,⟨C,h.lipschitz⟩,fun _ hw => h.le hw⟩

/-- The interior regularity still needed for the classical formulation of [46, Thm 3.2]. -/
def Regular (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop :=
  ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiffOn ℝ ∞ (envelope k f) (ball 0 1)

theorem classical_iff (hk : 1 ≤ k) (hkn : k ≤ N) :
    ClassicalBall ι k ↔ Regular ι k := by
  constructor
  · intro h f hf
    exact ((dirichlet hk hkn hf).1.regular_iff hk hkn).mpr (h.unit f hf)
  · intro h
    constructor
    intro f hf
    exact ⟨_,(dirichlet hk hkn hf).1.classical (h f hf)⟩

/-- On the quadratic subclass the envelope has interior smoothness without an assumption. -/
theorem regular_quadratic (hk : 1 ≤ k) (hkn : k ≤ N)
    {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) (hA : ∀ x ∈ ball 0 1, D2 f x = D2 f 0) :
    ContDiffOn ℝ ∞ (envelope k f) (ball 0 1) :=
  ((dirichlet hk hkn hf).1.regular_iff hk hkn).mpr
    (quadratic_dirichlet hk hkn zero_le_one hf hA)

end Hessian.Reg.Perron
