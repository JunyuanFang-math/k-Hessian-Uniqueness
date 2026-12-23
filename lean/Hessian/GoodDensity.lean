import Hessian.Tangent

/-! The pointwise differentiation hypothesis in Section 4 already
implies the lower bound for the density of a dominating measure. -/
open MeasureTheory Metric Filter Topology
noncomputable section
namespace Hessian.Tangent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]

/-- The variation estimate extends the almost everywhere lower bound
to each point at which the differentiation property holds. -/
theorem Good.one_le {τ ν : Measure X} [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure ν]
    {x : X} (h : Good τ ν x) (hdom : ν ≤ τ) : 1 ≤ density τ ν x := by
  apply sub_nonpos.mp
  apply ge_of_tendsto h.2
  filter_upwards [h.1] with r hr
  apply (le_div_iff₀ hr).mpr
  let K := closedBall x r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hd : IntegrableOn (density τ ν) K ν :=
    Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have hc : Integrable (fun _ => density τ ν x) (ν.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  calc
    _ = ∫ _ in K, 1 - density τ ν x ∂ν := by
      rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ y in K, ‖density τ ν y - density τ ν x‖ ∂ν := by
      apply integral_mono_ae (integrableOn_const hK.measure_lt_top.ne)
        (Integrable.sub hd hc).norm
      filter_upwards [ae_restrict_of_ae (ae_density_ge_one hdom)] with y hy
      rw [Real.norm_eq_abs]
      exact (sub_le_sub hy le_rfl).trans (le_abs_self _)
    _ ≤ _ := le_add_of_nonneg_left measureReal_nonneg

end Hessian.Tangent
