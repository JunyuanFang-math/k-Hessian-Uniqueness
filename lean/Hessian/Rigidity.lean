import Hessian.Descent
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The interface between the bounded tangent branch and the integral descent.
Euclidean space carries its Euclidean norm throughout, in particular in
the radial estimates and in the operator norm of the derivative.
-/

open Metric MeasureTheory Filter Topology
namespace Hessian
open Descent

/-- The order-zero energy, written in terms of first derivatives. -/
noncomputable def quotientEnergy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u v : X → ℝ) (x : X) : ℝ :=
  ‖fderiv ℝ u x - (u x / (u x + v x)) • fderiv ℝ (u+v) x‖ ^ 2 / |u x + v x|

/-- Verify the quotient gradient identity from the product rule applied to u = r Z. -/
theorem quotientEnergy_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hnz : ∀ x, u x + v x ≠ 0) (x : X) :
    quotientEnergy u v x =
      |u x + v x| * ‖fderiv ℝ (fun y => u y / (u y + v y)) x‖ ^ 2 := by
  let z := u + v
  let r := u / z
  have hid : r * z = u := funext fun y => div_mul_cancel₀ _ (hnz y)
  have hz : DifferentiableAt ℝ z x := (hu.add hv).differentiable one_ne_zero x
  have hr : DifferentiableAt ℝ r x := (hu.div (hu.add hv) hnz).differentiable one_ne_zero x
  have hd := fderiv_mul hr hz
  rw [hid] at hd
  change ‖fderiv ℝ u x - r x • fderiv ℝ z x‖ ^ 2 / |z x| =
    |z x| * ‖fderiv ℝ r x‖ ^ 2
  rw [hd, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    div_eq_iff (abs_ne_zero.mpr (show z x ≠ 0 from hnz x))]
  ring

local notation:max "Space" n:max => EuclideanSpace ℝ (Fin n)

/-- Analytic inputs for an individual pair. The limiting measure μ is
intended to be the Hessian measure of the auxiliary function G(w,z).
The set P encodes the common poles, separately from the representatives
w,z which are specified almost everywhere for volume. -/
structure RigidityWitness (n k : ℕ) (w z : Space n → ℝ) (μ : Measure (Space n))
    (P : Set (Space n)) where
  lower : 2 ≤ k
  upper : 2*k ≤ n
  finite : IsFiniteMeasureOnCompacts μ
  ν : ℕ → Measure (Space n)
  finiteApprox : ∀ m, IsFiniteMeasureOnCompacts (ν m)
  u : ℕ → Space n → ℝ
  v : ℕ → Space n → ℝ
  a : ℕ → ℕ → Space n → ℝ
  measurableW : Measurable w
  measurableZ : Measurable z
  smooth : ∀ m, ContDiff ℝ 1 (u m) ∧ ContDiff ℝ 1 (v m)
  negative : ∀ m x, u m x < 0 ∧ v m x < 0
  decreasing : Antitone (fun m x => u m x + v m x)
  limits : ∀ᵐ x ∂volume, w x < 0 ∧ z x < 0 ∧
    Tendsto (fun m => u m x) atTop (𝓝 (w x)) ∧
    Tendsto (fun m => v m x) atTop (𝓝 (z x))
  compactUpper : ∀ S : Set (Space n), IsCompact S → ∀ ε : ℝ, μ.real S < ε →
    ∀ᶠ m in atTop, (ν m).real S < ε
  poles : ∀ x ∈ P, Tendsto (fun m => u m x + v m x) atTop atBot
  continuousEnergy : ∀ i < k, ∀ m, Continuous (a i m)
  nonnegativeEnergy : ∀ i < k, ∀ m x, 0 ≤ a i m x
  domination : ∀ m, ∀ S : Set (Space n), IsCompact S →
    2 * (∫ x in S, a (k-1) m x) ≤ (ν m).real S
  step : ∀ i < k-1, ∃ e g : ℕ → Space n → ℝ,
    RadialData (n-(i+1)) (n-2*(i+1)) (mass volume (closedBall 0) (a i))
      (mass volume (closedBall 0) e) (mass volume (closedBall 0) g) ∧
    ∀ R > 0, let S := fun (L : ℝ) m => {x | -L ≤ u m x + v m x}
      ProductBound 2 (volume.restrict (closedBall 0 R)) S (a (i+1)) e ∧
      ProductBound 1 (volume.restrict (closedBall 0 R)) S (a (i+1)) g
  zero : ∀ m, a 0 m = quotientEnergy (u m) (v m)

/-- A witness and concentration of its limiting measure on the common poles. -/
def RigidityInputs (n k : ℕ) (w z : Space n → ℝ) : Prop :=
  ∃ (μ : Measure (Space n)) (P : Set (Space n)), μ Pᶜ = 0 ∧
    Nonempty (RigidityWitness n k w z μ P)

variable {n k : ℕ} {w z : Space n → ℝ} {μ : Measure (Space n)} {P : Set (Space n)}

theorem RigidityWitness.inputs (W : RigidityWitness n k w z μ P) (hc : μ Pᶜ = 0) :
    RigidityInputs n k w z := ⟨μ, P, hc, ⟨W⟩⟩

/-- Deduce proportionality, using the actual analytic induction. -/
theorem RigidityInputs.proportional (h : RigidityInputs n k w z) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, w x = c * z x := by
  obtain ⟨ρ, S, hρ, ⟨W⟩⟩ := h
  let : IsFiniteMeasureOnCompacts ρ := W.finite
  let : ∀ m, IsFiniteMeasureOnCompacts (W.ν m) := W.finiteApprox
  have hs : ∀ᵐ x ∂ρ, x ∈ S := ae_iff.mpr hρ
  apply Descent.proportional W.lower W.upper W.a W.measurableW W.measurableZ
    W.smooth W.negative W.decreasing W.limits W.compactUpper
    (hs.mono W.poles) _ W.domination W.step
  · intro m x
    rw [W.zero, quotientEnergy_eq (W.smooth m).1
      (W.smooth m).2
      (fun y => (add_neg (W.negative m y).1 (W.negative m y).2).ne)]
  · intro i hi m R _
    exact ⟨(W.continuousEnergy i hi m).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _), Eventually.of_forall (W.nonnegativeEnergy i hi m)⟩

/-- Transfer the same constant to every local volume measure. -/
theorem RigidityInputs.of_ac (h : RigidityInputs n k w z)
    (vol : ℕ → Measure (Space n)) (hac : ∀ R, vol R ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ R, ∀ᵐ x ∂vol R, w x = c * z x := by
  obtain ⟨c, hc, heq⟩ := h.proportional
  exact ⟨c, hc, fun R => heq.filter_mono (hac R).ae_le⟩

end Hessian
