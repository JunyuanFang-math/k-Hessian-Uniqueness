import Hessian.GradientMean
import Hessian.RegSubmean
import Hessian.Conditional

/-! Transfer the interior bound to the coordinates of Lemma 4.3. -/
open MeasureTheory Metric Set
open scoped ContDiff
noncomputable section
namespace Hessian.Gradient
open ClassicalBounds Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- Orthonormal changes of coordinates preserve the admissibility condition,
the equation and the norm of the derivative. The local supremum bound thus
implies the mean bound required in the Liouville argument. -/
theorem transfer {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ {U : Set (TW2.Space N)}, IsOpen U → ∀ {p : TW2.FieldFn N},
      ContDiffOn ℝ ∞ p U → (∀ y ∈ U, TW2.Cone k (TW2.hess p y)) →
      ∀ {c : ℝ}, 0 < c → (∀ y ∈ U, TW2.F k p y = c) →
      ∀ a : TW2.Space N, ∀ r : ℝ, 0 < r → closedBall a r ⊆ U →
      ∀ M : ℝ, 0 < M → (∀ y ∈ closedBall a r, |p y| ≤ M) →
      ‖fderiv ℝ p a‖ ≤ C * M / r) :
    ∃ D : ℝ, ∀ R : ℝ, 0 < R → ∀ p : Space ι → ℝ, smooth k R p →
      ∀ c : ℝ, 0 < c → (∀ y ∈ ball 0 R, op k p y = c) →
      ∀ y ∈ ball 0 (R/2), ‖fderiv ℝ p y‖ ≤ D/R * Liouville.mean volume p R := by
  obtain ⟨D,hD⟩ := mean_bound (volume : Measure (Space ι)) C hc
  refine ⟨D, ?_⟩
  intro R hR p hp c hpos heq
  apply hD R hR p hp.1
  · exact fun x hx => (hp.2.1.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hx)
  let e := changeBasis ι
  let U := e ⁻¹' ball 0 R
  have hU : IsOpen U := isOpen_ball.preimage e.continuous
  have hd : ContDiffOn ℝ ∞ (p ∘ e) U :=
    hp.2.1.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have ha (z) (hz : z ∈ U) : TW2.Cone k (TW2.hess (p ∘ e) z) := by
    rw [show e = changeBasis ι from rfl, changeBasis_H, TW2Bridge.cone_iff]
    exact hp.2.2 (e z) hz
  have hf (z) (hz : z ∈ U) : TW2.F k (p ∘ e) z = c := by
    rw [TW2.F, show e = changeBasis ι from rfl, changeBasis_H, TW2Bridge.minors_eq_sigma]
    exact heq (e z) hz
  intro x r hr hs M hM hb
  have hem (z) (hz : z ∈ closedBall (e.symm x) r) : e z ∈ closedBall x r := by
    change z ∈ e ⁻¹' closedBall x r
    rwa [LinearIsometryEquiv.preimage_closedBall]
  have hg := h hU hd ha hpos hf (e.symm x) r hr (fun z hz => hs (hem z hz))
    M hM (fun z hz => hb (e z) (hem z hz))
  have hn : ‖fderiv ℝ (p ∘ e) (e.symm x)‖ = ‖fderiv ℝ p x‖ := by
    change ‖fderiv ℝ (p ∘ e.toContinuousLinearEquiv) (e.symm x)‖ = _
    rw [e.toContinuousLinearEquiv.comp_right_fderiv]
    change ‖(fderiv ℝ p (e (e.symm x))).comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = _
    rw [e.apply_symm_apply]
    exact (fderiv ℝ p x).opNorm_comp_linearIsometryEquiv e
  rwa [hn] at hg

end Hessian.Gradient
