import ExistDiameter
import ExistPolyUnit
import ExistDirect

/-! Theorem 1.4 for all k, with independent reductions to classical
ball problems and a second proof for k = 1 by polynomial inversion. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n k : ℕ} {Ω : Set (Point n)}

theorem existence_of_smooth_unit (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω) (h : SmoothUnit n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_1_3_of_smooth_balls hk hkn ho (smooth_balls_of_unit h) μ

/-- This is the restriction of the classical existence input to polynomial
data on the unit ball. Only interior C² regularity is requested. -/
theorem existence_of_polynomial_unit (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω) (h : PolynomialUnit n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_polynomial_balls hk hkn ho (polynomial_balls_of_unit hk hkn h) μ

theorem polynomial_unit_linear (hn : 1 ≤ n) : PolynomialUnit n 1 := by
  intro f g m l hf hg hp
  obtain ⟨p,hp',he,ht⟩ := Poisson.solve hn (0 : TW2.Space n) (r := 1) one_pos hf hg
  refine ⟨p,hp'.contDiffOn,?_,ht⟩
  intro x hx
  refine ⟨Poisson.admissible ?_,congrFun he x⟩
  rw [he]
  exact (hp x (subset_closure hx)).le

/-- The two assertions together for the linear equation.
The proof has no auxiliary solvability hypothesis. -/
theorem theorem_1_3_linear (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ u, BoundaryClass 1 (hessianMeasure 1) u ∧ hessianMeasure 1 u = μ ∧
      (∀ v, BoundaryClass 1 (hessianMeasure 1) v → hessianMeasure 1 v = μ → v = u) ∧
      ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass 1 (hessianMeasure 1) (s i)) →
      MassBound (fun i => hessianMeasure 1 (s i)) →
      (∀ ψ : Ω → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun i => ∫ x, ψ x ∂hessianMeasure 1 (s i)) atTop (𝓝 (∫ x, ψ x ∂μ))) →
      GlobalL1 (dx Ω) s u := by
  obtain ⟨u,⟨hu,he⟩,uniq⟩ := existence_1_3_linear hn ho μ
  refine ⟨u,hu,he,fun v hv hm => uniq v ⟨hv,hm⟩,?_⟩
  intro s hs hb hl
  obtain ⟨v,hv,hm,_,ht⟩ := stability_1_3 le_rfl hn ho hs hb hl
  rwa [uniq v ⟨hv,hm⟩] at ht

/-- The two assertions of Theorem 1.4 for the same solution. -/
theorem theorem_1_3 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ ∧
      (∀ v, BoundaryClass k (hessianMeasure k) v → hessianMeasure k v = μ → v = u) ∧
      ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k (hessianMeasure k) (s i)) →
      MassBound (fun i => hessianMeasure k (s i)) →
      (∀ ψ : Ω → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun i => ∫ x, ψ x ∂hessianMeasure k (s i)) atTop (𝓝 (∫ x, ψ x ∂μ))) →
      GlobalL1 (dx Ω) s u := by
  obtain ⟨u,⟨hu,he⟩,uniq⟩ := theorem_1_3_ii hk hkn ho μ
  refine ⟨u,hu,he,fun v hv hm => uniq v ⟨hv,hm⟩,?_⟩
  intro s hs hb hl
  obtain ⟨v,hv,hm,_,ht⟩ := stability_1_3 hk hkn ho hs hb hl
  rwa [uniq v ⟨hv,hm⟩] at ht

-- Current manuscript number, with the original declaration retained.
alias Paper.theorem_1_4 := theorem_1_3

end Hessian.Verified
