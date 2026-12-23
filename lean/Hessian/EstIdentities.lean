import Hessian.EstLocal

/-! The sum inequality, the estimate away from common poles and the
order-zero identity used in the proof of Lemma 3.1. -/
open MeasureTheory Set Matrix
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

theorem addition (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) (hu : Phi k u) (hv : Phi k v) :
    Phi k (u+v) ∧ hessianMeasure k u + hessianMeasure k v ≤ hessianMeasure k (u+v) := by
  have hs := Addition.phi_sum hk hkn hΩ hu hv
  exact ⟨hs, Addition.measure_sum hk hkn hΩ (hessian_graph hk hkn hΩ hu)
    (hessian_graph hk hkn hΩ hv) (hessian_graph hk hkn hΩ hs)⟩

theorem off_poles (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) (hu : Phi k u) (hv : Phi k v)
    {ν : Measure Ω} (h₁ : ν ≤ hessianMeasure k u) (h₂ : ν ≤ hessianMeasure k v) :
    ν.restrict (poles u v)ᶜ ≤ hessianMeasure k (u ⊔ v) := by
  let _ := hΩ.locallyCompactSpace
  let _ := Locality.finite_dx hΩ
  have c := (local_laws hk hkn hΩ).1.calculus hΩ
  have h : Locality.Rules (Phi k) (hessianMeasure k) (dx Ω) :=
    ⟨fun hf => hf.upper,fun hf => hf.noTop,fun hf => (c.graph hf).finiteAE,
     fun hf => (c.graph hf).radon.1,fun hf hg => hf.maximum hg,c.shift,
     fun ha hf hl => (c.continuity ha hf hl).1⟩
  exact Locality.off_poles h c.localEq hu hv h₁ h₂

/-- At order zero the matrix argument may be any symmetric matrix. -/
theorem zero_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    {U V : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V)
    (hnz : ∀ x, U x + V x ≠ 0) (x : EuclideanSpace ℝ (Unit ⊕ ι)) :
    Error.energy A (Step.Data.numerator U V x) (U x + V x) 0 =
      |U x + V x| * ‖fderiv ℝ (fun y => U y / (U y + V y)) x‖ ^ 2 :=
  (Step.Data.zero_energy hs U V x).trans (quotientEnergy_eq hu hv hnz x)

end Hessian.Verified
