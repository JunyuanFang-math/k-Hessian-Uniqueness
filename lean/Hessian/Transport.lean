import Hessian.PoleLimit

open MeasureTheory
namespace Hessian.Transport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {e : X → Y} {R : Set X}

/-- Restricting both measures preserves the density on the patch,
even when the numerator has a singular part. -/
theorem rnDeriv_patch (hr : MeasurableSet R) (τ ν : Measure X)
    [SigmaFinite τ] [SigmaFinite ν] :
    (τ.restrict R).rnDeriv (ν.restrict R) =ᵐ[ν.restrict R] τ.rnDeriv ν := by
  refine (Measure.eq_rnDeriv (s := (τ.singularPart ν).restrict R)
    (Measure.measurable_rnDeriv τ ν) ((Measure.mutuallySingular_singularPart τ ν).mono
      Measure.restrict_le_self Measure.restrict_le_self) ?_).symm
  rw [← restrict_withDensity hr, ← Measure.restrict_add, Measure.singularPart_add_rnDeriv]

/-- Densities in the coordinate patch agree with the original densities
almost everywhere for the restricted denominator. -/
theorem density_map (he : MeasurableEmbedding e) (hr : MeasurableSet R)
    (τ ν : Measure X) [SigmaFinite τ] [SigmaFinite ν] :
    ∀ᵐ x ∂ν.restrict R, Tangent.density ((τ.restrict R).map e) ((ν.restrict R).map e) (e x) =
      Tangent.density τ ν x := by
  filter_upwards [(he.rnDeriv_map (τ.restrict R) (ν.restrict R)).trans
    (rnDeriv_patch hr τ ν)] with x hx
  exact congrArg ENNReal.toReal hx

end Hessian.Transport
