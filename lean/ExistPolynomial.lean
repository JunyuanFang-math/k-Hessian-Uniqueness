import ExistMain
import ExistUniform
import ExistPoissonSolve

/-! Polynomial data on balls suffice. In the linear case finite-dimensional
inversion supplies this local theorem without an existence assumption. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Verified
open Restriction TW2Bridge
variable {n k : ℕ} {Ω : Set (Point n)}

def PolynomialBalls (n k : ℕ) : Prop :=
  ∀ (a : TW2.Space n) (r : ℝ), 0 < r →
    let D := coord n '' ball a r
    ∀ f g : Point n → ℝ, ∀ m l : ℕ, f ∈ Poisson.P n m → g ∈ Poisson.P n l →
      (∀ x ∈ closure D, 0 < f x) →
      ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
        hessianMeasure k (liftField p) = dataMeasure D f ∧
        Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

theorem poisson_polynomial_balls (hn : 1 ≤ n) : PolynomialBalls n 1 := by
  intro a r hr D f g m l hf hg hp
  obtain ⟨p,hp',he,ht⟩ := Poisson.solve hn a hr hf hg
  have hs (x) (hx : x ∈ D) : closedCone 1 (hessian p x) ∧ F 1 p x = f x := by
    refine ⟨Poisson.admissible ?_,congrFun he x⟩
    rw [he]
    exact (hp x (subset_closure hx)).le
  obtain ⟨hphi,hmeas⟩ := classical_density le_rfl hn (Poisson.open_ball a r) hp'.contDiffOn hs
  exact ⟨_,hp'.continuous.comp continuous_subtype_val,hphi,hmeas,ht⟩

theorem smooth_of_polynomial_balls (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : PolynomialBalls n k) : SmoothDirichlet k Ω := by
  apply smooth_of_local hk hkn ho
  intro x
  obtain ⟨R,hx,hR,hc,a,r,hr,he⟩ := ball_patch ho.1 x
  refine ⟨R,hx,hR,hc,?_⟩
  intro f hf hp w hw
  have hopen := Restriction.isOpen ho.1 R
  have hb := ho.2.2.2.1.subset (patch_subset R)
  have hK := hb.isCompact_closure
  apply local_of_approx hk hkn hopen hb f hp (w ∘ inc R)
  intro ε hε
  obtain ⟨i,hi⟩ := (LocalDirichlet.step_limit.eventually_lt_const (half_pos hε)).exists
  obtain ⟨g,hg,herr⟩ := LocalDirichlet.approximate_trace ho.1 R hR hc w hw i
  obtain ⟨m,u,hu,heu⟩ := Poisson.approx hK (hf.continuous.add
    (continuous_const (y := ε/2))) (half_pos hε)
  obtain ⟨l,v,hv,hev⟩ := Poisson.approx hK hg.continuous (half_pos hε)
  have hden (z) (hz : z ∈ closure (patch R)) : f z < u z ∧ u z < f z + ε := by
    have h' := abs_lt.mp (heu z hz)
    simp only [Pi.add_apply] at h'
    constructor <;> linarith
  have hpos (z) (hz : z ∈ closure (patch R)) : 0 < u z :=
    (hp z).trans_lt (hden z hz).1
  have hs : ∃ p : patch R → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = dataMeasure (patch R) u ∧
      Tendsto (fun y => p y - v y.val) (cocompact (patch R)) (𝓝 0) := by
    rw [he] at hpos ⊢
    exact h a r hr u v m l hu hv hpos
  obtain ⟨p,hp',hpk,hpf,ht⟩ := hs
  refine ⟨p,u,v,hp',hpk,hpf,ht,fun y => ⟨(hden _ (subset_closure y.property)).1.le,
    (hden _ (subset_closure y.property)).2.le⟩,?_⟩
  intro y
  exact (abs_sub_le _ (g y.val) _).trans ((add_le_add
    (hev _ (subset_closure y.property)).le ((herr y).trans hi.le)).trans_eq (add_halves ε))

theorem existence_of_polynomial_balls (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω) (h : PolynomialBalls n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_smooth hk hkn ho (smooth_of_polynomial_balls hk hkn ho h) μ

/-- Theorem 1.3(ii) for k = 1. No Dirichlet theorem is assumed. -/
theorem existence_1_3_linear (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass 1 (hessianMeasure 1) u ∧ hessianMeasure 1 u = μ :=
  existence_of_polynomial_balls le_rfl hn ho (poisson_polynomial_balls hn) μ

end Hessian.Verified
