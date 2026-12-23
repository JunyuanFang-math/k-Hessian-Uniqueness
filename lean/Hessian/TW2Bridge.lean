import Hessian.Sigma
import Hessian.TW2Operators
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate change for the smooth Hessian operator

The Euclidean norm in the transferred project and the product norm on
`Hessian.Point n` induce the same smooth structure. The coordinate change
preserves volume and all principal minors of the Hessian.
-/

open MeasureTheory
noncomputable section
namespace Hessian.TW2Bridge

variable {n : ℕ}

/-- The coordinate map from Euclidean space to the product of real lines. -/
def coord (n : ℕ) : TW2.Space n ≃L[ℝ] Point n := EuclideanSpace.equiv (Fin n) ℝ

theorem coord_volume (n : ℕ) : MeasurePreserving (coord n) :=
  PiLp.volume_preserving_ofLp (Fin n)

theorem coord_symm_volume (n : ℕ) : MeasurePreserving (coord n).symm :=
  PiLp.volume_preserving_toLp (Fin n)

theorem minors_eq_sigma (k : ℕ) (A : Mat n) : TW2.minors k A = sigma k A := by
  match k with
  | 0 => rw [TW2.minors, Sigma.sigma_eq, Sigma.sigma_zero]
  | 1 => exact (Sigma.sigma_one A).symm
  | _ + 2 => rfl

theorem cone_iff (k : ℕ) (A : Mat n) :
    TW2.Cone k A ↔ A.IsSymm ∧ closedCone k A := by
  simp only [TW2.Cone, closedCone, Matrix.isHermitian_iff_isSymm, minors_eq_sigma]

/-- Both derivatives transform by the same linear change of coordinates. -/
theorem hess_comp (f : Point n → ℝ) (x : TW2.Space n) :
    TW2.hess (f ∘ coord n) x = hessian f (coord n x) := by
  let e := (coord n).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have h : fderiv ℝ (f ∘ coord n) = e ∘ (fderiv ℝ f ∘ coord n) := by
    funext y
    rw [(coord n).comp_right_fderiv]
    rfl
  ext i j
  unfold TW2.hess hessian
  rw [h, e.comp_fderiv, (coord n).comp_right_fderiv]
  rfl

theorem F_comp (k : ℕ) (f : Point n → ℝ) (x : TW2.Space n) :
    TW2.F k (f ∘ coord n) x = F k f (coord n x) := by
  rw [TW2.F, hess_comp, minors_eq_sigma, F]

theorem smoothK_iff {Ω : Set (Point n)} (hΩ : IsOpen Ω) (k : ℕ) (f : Point n → ℝ) :
    TW2.SmoothK k (coord n ⁻¹' Ω) (f ∘ coord n) ↔
    ∀ x ∈ Ω, ContDiffAt ℝ 2 f x ∧ closedCone k (hessian f x) := by
  unfold TW2.SmoothK
  rw [(coord n).contDiffOn_comp_iff]
  constructor
  · rintro ⟨hc, ha⟩ x hx
    have hp := ha ((coord n).symm x) (by simpa)
    rw [hess_comp, ContinuousLinearEquiv.apply_symm_apply, cone_iff] at hp
    exact ⟨hc.contDiffAt (hΩ.mem_nhds hx), hp.2⟩
  · intro h
    refine ⟨fun x hx => (h x hx).1.contDiffWithinAt, ?_⟩
    intro y hy
    rw [hess_comp, cone_iff]
    refine ⟨?_, (h _ hy).2⟩
    ext i j
    exact (h _ hy).1.isSymmSndFDerivAt (by simp) _ _

end Hessian.TW2Bridge
