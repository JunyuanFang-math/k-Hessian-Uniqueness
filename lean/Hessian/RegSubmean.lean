import Hessian.ClassicalBounds
import Hessian.TW2Bridge
import Hessian.EstIntegrable

/-! The submean inequality for the smooth approximations in Section 3. -/
open MeasureTheory Metric
open Hessian.Growth
noncomputable section
namespace Hessian.ClassicalBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => EuclideanSpace ℝ (Unit ⊕ ι)
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "X" => TW2.Space (Fintype.card (Unit ⊕ ι))

/-- The orthonormal change from the coordinates of the Hessian estimates
to those of the proportionality lemma. -/
def changeBasis (ι : Type*) [Fintype ι] :
    TW2.Space (Fintype.card (Unit ⊕ ι)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Unit ⊕ ι) :=
  ((EuclideanSpace.basisFun (Unit ⊕ ι) ℝ).reindex (idx ι).symm).repr.symm

theorem changeBasis_axis (i : Fin N) :
    changeBasis ι (TW2.basisVec i) = axis (idx ι i) := by
  rw [changeBasis, TW2.basisVec, OrthonormalBasis.repr_symm_single,
    OrthonormalBasis.reindex_apply, Equiv.symm_symm, EuclideanSpace.basisFun_apply]
  rfl

theorem changeBasis_H (f : Y → ℝ) (x : X) :
    TW2.hess (f ∘ changeBasis ι) x = pull (H f (changeBasis ι x)) := by
  let E := (changeBasis ι).toContinuousLinearEquiv
  let e := E.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have h : fderiv ℝ (f ∘ E) = e ∘ (fderiv ℝ f ∘ E) := by
    funext y
    rw [E.comp_right_fderiv]
    rfl
  ext i j
  change TW2.hess (f ∘ E) x i j = _
  unfold TW2.hess
  rw [h, e.comp_fderiv, E.comp_right_fderiv]
  change fderiv ℝ (fderiv ℝ f) (changeBasis ι x) (changeBasis ι (TW2.basisVec i))
    (changeBasis ι (TW2.basisVec j)) = _
  rw [changeBasis_axis, changeBasis_axis]
  rfl

theorem changeBasis_F (f : Y → ℝ) (x : X) (l : ℕ) :
    TW2.F l (f ∘ changeBasis ι) x = F l f (changeBasis ι x) := by
  rw [TW2.F, changeBasis_H, TW2Bridge.minors_eq_sigma, sig_pull]
  rfl

/-- Each smooth admissible approximation satisfies the submean inequality
on balls centered at any point, including a pole of its limit. -/
theorem good_submean {u : Y → ℝ} (hk : 1 ≤ k) (hu : good k u)
    (x : Y) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) * u x ≤ ∫ y in ball x r, u y := by
  have h := (changeBasis ι).measurePreserving.restrict_preimage
    (show MeasurableSet (ball x r) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball] at h
  have hi := h.integral_comp (G := ℝ) (changeBasis ι).toHomeomorph.measurableEmbedding
  have hv : volume.real (ball ((changeBasis ι).symm x) r) = volume.real (ball x r) := by
    simpa only [setIntegral_one_eq_measureReal] using hi (fun _ => (1 : ℝ))
  have hΔ (z : X) : 0 ≤ TW2.F 1 (u ∘ changeBasis ι) z := by
    rw [changeBasis_F]
    exact hu.sign hk _
  have hs := TW2.average_lower ((changeBasis ι).symm x) hr
    (hu.two.comp (changeBasis ι).contDiff) (fun z _ => hΔ z)
  simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, hv, hi u] using hs

end Hessian.ClassicalBounds
