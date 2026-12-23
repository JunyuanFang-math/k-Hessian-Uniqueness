import Hessian.ApproxHeat

/-! Averaging the local heat inequality with a smooth kernel. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Hessian.Approx

variable {n : ℕ} {g ψ : Point n → ℝ}

theorem convolution_compact (hc : HasCompactSupport ψ) (hg : HasCompactSupport g) :
    HasCompactSupport (ψ ⋆[lsmul ℝ ℝ, volume] g) :=
  hc.convolution (lsmul ℝ ℝ) hg

private theorem convolution_swap :
    ψ ⋆[lsmul ℝ ℝ, volume] g = g ⋆[lsmul ℝ ℝ, volume] ψ := by
  funext x
  rw [convolution_eq_swap, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

/-- A continuous compactly supported third factor ensures absolute integrability
of the double convolution at every point. -/
private theorem convolution_assoc_compact {k : Point n → ℝ} (hi : Integrable k)
    (hg : Integrable g) (hp : Continuous ψ) (hc : HasCompactSupport ψ) (x : Point n) :
    ((k ⋆[lsmul ℝ ℝ, volume] g) ⋆[lsmul ℝ ℝ, volume] ψ) x =
      (k ⋆[lsmul ℝ ℝ, volume] (g ⋆[lsmul ℝ ℝ, volume] ψ)) x := by
  refine convolution_assoc' _ _ _ _ (fun _ _ _ => mul_assoc _ _ _)
    (hi.ae_convolution_exists _ hg)
    (Eventually.of_forall (hc.convolutionExists_right _ hg.locallyIntegrable hp)) ?_
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hp
  have hprod : Integrable (fun p : Point n × Point n => k p.2 * g (p.1 - p.2))
      (volume.prod volume) := hi.convolution_integrand (lsmul ℝ ℝ) hg
  have hw : Continuous (fun p : Point n × Point n => ψ (x - p.1)) :=
    hp.comp (continuous_const.sub continuous_fst)
  simpa only [lsmul_apply, smul_eq_mul, mul_assoc] using!
    hprod.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall fun p => hC (x - p.1))

theorem heat_smooth_bound {B : Mat n} {s : ℝ} (hs : 0 < s) (hi : Integrable (ker B s))
    (hg : Integrable g) (hp : Continuous ψ)
    (hc : HasCompactSupport ψ) (hp0 : ∀ z, 0 ≤ ψ z)
    (x : Point n) (D : ℝ)
    (h : ∀ᵐ y ∂volume, ψ (x - y) ≠ 0 → heat B g s y ≤ mass B * g y + D) :
    heat B (ψ ⋆[lsmul ℝ ℝ, volume] g) s x ≤
      mass B * (ψ ⋆[lsmul ℝ ℝ, volume] g) x + D * (∫ z, ψ z) := by
  rw [heat_eq B _ hs, convolution_swap (ψ := ψ) (g := g),
    ← convolution_assoc_compact hi hg hp hc]
  have hleft : Integrable (fun y => (ker B s ⋆[lsmul ℝ ℝ, volume] g) y * ψ (x - y)) :=
    hc.convolutionExists_right (lsmul ℝ ℝ)
      (hi.integrable_convolution (lsmul ℝ ℝ) hg).locallyIntegrable hp x
  have hright : Integrable (fun y => g y * ψ (x - y)) :=
    hc.convolutionExists_right (lsmul ℝ ℝ) hg.locallyIntegrable hp x
  have hw : Integrable (fun y => ψ (x - y)) :=
    (hp.integrable_of_hasCompactSupport hc).comp_sub_left x
  calc
    _ ≤ ∫ y, mass B * (g y * ψ (x - y)) + D * ψ (x - y) := by
      apply integral_mono_ae hleft ((hright.const_mul _).add (hw.const_mul _))
      filter_upwards [h] with y hy
      change (ker B s ⋆[lsmul ℝ ℝ, volume] g) y * ψ (x - y) ≤
        mass B * (g y * ψ (x - y)) + D * ψ (x - y)
      rw [← heat_eq B _ hs, ← mul_assoc, ← add_mul]
      by_cases hz : ψ (x - y) = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_right (hy hz) (hp0 _)
    _ = _ := by
      rw [integral_add (hright.const_mul _) (hw.const_mul _), integral_const_mul,
        integral_const_mul, integral_sub_left_eq_self]
      rfl

end Hessian.Approx
