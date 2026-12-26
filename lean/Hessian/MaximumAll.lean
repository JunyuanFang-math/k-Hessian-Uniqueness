import Hessian.SectionFour
import Hessian.LinearMaximum
import Hessian.LargeMaximum
import Hessian.DirectComparison
import Hessian.TraceCollar
import Hessian.EstPhi

/-! The maximum inequality on open sets and comparison on bounded open sets.
All ranges use the constructed measure and no auxiliary PDE hypotheses. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω} {ν : Measure Ω}

namespace Verified

theorem maximum_all (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen Ω) (hu : Phi k u) (hv : Phi k v)
    (a : ν ≤ hessianMeasure k u) (b : ν ≤ hessianMeasure k v) :
    ν ≤ hessianMeasure k (u ⊔ v) := by
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    exact maximum_one hkn ho hu hv a b
  rcases le_or_gt (2*k) n with hn|hn
  · exact maximum_middle h hn ho hu hv a b
  · exact maximum_large hk hkn hn ho hu hv a b

/-- The maximum inequality (Theorem 1.2) with C² upper tests. The name retains the original numbering. -/
theorem theorem_1_1 (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen Ω) (hu : PaperPhi k u) (hv : PaperPhi k v)
    (a : ν ≤ hessianMeasure k u) (b : ν ≤ hessianMeasure k v) :
    ν ≤ hessianMeasure k (u ⊔ v) :=
  maximum_all hk hkn ho ((paperPhi_iff hk hkn ho).mp hu) ((paperPhi_iff hk hkn ho).mp hv) a b

theorem maximum_endpoints (hk : 1 ≤ k) (hkn : k ≤ n) (_h : k = 1 ∨ n < 2*k)
    (ho : IsOpen Ω) (hu : PaperPhi k u) (hv : PaperPhi k v)
    (a : ν ≤ hessianMeasure k u) (b : ν ≤ hessianMeasure k v) :
    ν ≤ hessianMeasure k (u ⊔ v) :=
  theorem_1_1 hk hkn ho hu hv a b

/-- Comparison (Theorem 1.1) with the pointwise collar condition. The name retains the original numbering. -/
theorem corollary_1_2 (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : PaperPhi k u) (hv : PaperPhi k v)
    (hm : hessianMeasure k v ≤ hessianMeasure k u) (hc : CollarOrder u v) : u ≤ v :=
  compare_from_max hk hkn ho hb (maximum_all hk hkn ho)
    ((paperPhi_iff hk hkn ho).mp hu) ((paperPhi_iff hk hkn ho).mp hv) hc hm

/-- The final assertion of Theorem 1.1. Equality of the finite limits
is enough even without assuming continuity of the boundary datum. -/
theorem unique_trace (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : PaperPhi k u) (hv : PaperPhi k v)
    (he : hessianMeasure k u = hessianMeasure k v) {φ : frontier Ω → ℝ}
    (tu : ∀ y : frontier Ω, Tendsto u (comap (fun x : Ω => x.val) (𝓝 y.val)) (𝓝 (φ y : EReal)))
    (tv : ∀ y : frontier Ω, Tendsto v (comap (fun x : Ω => x.val) (𝓝 y.val)) (𝓝 (φ y : EReal))) :
    u = v :=
  le_antisymm (corollary_1_2 hk hkn ho hb hu hv he.ge (collar_of_trace ho hb tu tv))
    (corollary_1_2 hk hkn ho hb hv hu he.le (collar_of_trace ho hb tv tu))

/-- Only the uniqueness clause in Theorem 1.4. -/
theorem unique_all (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : BoundaryClass k (hessianMeasure k) v)
    (he : hessianMeasure k u = hessianMeasure k v) : u = v :=
  unique_from_max hk hkn ho (maximum_all hk hkn ho.1) hu hv he

theorem unique_endpoints (hk : 1 ≤ k) (hkn : k ≤ n) (_h : k = 1 ∨ n < 2*k)
    (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : BoundaryClass k (hessianMeasure k) v)
    (he : hessianMeasure k u = hessianMeasure k v) : u = v :=
  unique_all hk hkn ho hu hv he

/-! The current manuscript numbers are available in `Paper`.
The original declarations remain available to earlier proofs and audits. -/
namespace Paper

alias theorem_1_1 := Hessian.Verified.corollary_1_2
alias unique_trace := Hessian.Verified.unique_trace
alias theorem_1_2 := Hessian.Verified.theorem_1_1

end Paper
end Verified
end Hessian
