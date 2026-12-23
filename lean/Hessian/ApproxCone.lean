import Hessian.ApproxAverage
import Hessian.ApproxFubini
import Hessian.ApproxLocal
import Hessian.ApproxPatch
import Hessian.ApproxTrace
import Hessian.SmoothIBPPath
import Hessian.TW2Goals

/-! Preservation of the closed Gårding cone under local smoothing.
The small heat-time error survives averaging and is of higher order
than the Hessian term. Separation then recovers every cone inequality. -/

open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {B : Mat n}
local notation "X" => Point n
variable {Ω K U : Set (Point n)} {u : FieldOn Ω}

open Mollification

theorem gap_cone (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) (hu : Phi k u)
    (hfin : ∀ᵐ x ∂dx Ω, u x ≠ ⊥)
    (hint : ∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω))
    (U : Set X) (hU : U ⊆ Ω) (ho : IsOpen U) (hl : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hc : IsCompact K) (hlk : closure U ⊆ interior K) (hkΩ : K ⊆ Ω)
    {C : ℝ} (hub : ∀ y : Ω, y.val ∈ K → u y ≤ ↑C) :
    ∀ ψ : X → ℝ,
    ContDiff ℝ 3 ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) → ∀ x : X,
    (∀ y, ψ (x-y) ≠ 0 → y ∈ U) →
    closedCone k (-hessian (ψ ⋆[lsmul ℝ ℝ, volume] (fun y => (gap u C hU y).toReal)) x) := by
  have huk : U ⊆ K := subset_closure.trans (hlk.trans interior_subset)
  obtain ⟨hg,hgf⟩ := gap_integrable hΩ hu hfin hint ho hl hi hU C
  let g := fun y => (gap u C hU y).toReal
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hl
    intro y hy
    by_contra hh
    have h : y ∉ U := fun h => hh (subset_closure h)
    exact hy (by simp [g, gap, h])
  intro ψ hψ hψc hψn x hx
  have hsm : ContDiff ℝ 3 (ψ ⋆[lsmul ℝ ℝ, volume] g) :=
    hψc.contDiff_convolution_left _ hψ hg.locallyIntegrable
  have hsym : (hessian (ψ ⋆[lsmul ℝ ℝ, volume] g) x).IsSymm :=
    SmoothIBP.symm_hess (hsm.of_le (by norm_num)) x
  apply cone_of_elliptic hk hkn hsym.neg
  intro B hb hp
  rw [Matrix.mul_neg, trace_neg, neg_nonneg]
  have hcc : HasCompactSupport (ψ ⋆[lsmul ℝ ℝ, volume] g) :=
    convolution_compact hψc hgc
  apply trace_nonpos hb hsm hcc x ((∫ y, g y) * (∫ y, ψ y))
  filter_upwards [self_mem_nhdsWithin, heat_gap_bound hΩ hu hb hp hc hkΩ hub hU ho hl hlk hg hgf]
    with s hs ht
  have hs' : 0 < s := hs
  rw [mul_right_comm (∫ y, g y) (∫ y, ψ y)]
  refine heat_smooth_bound hs' (ker_integrable_s hb hs') hg hψ.continuous hψc hψn x _ ?_
  filter_upwards [hgf] with y hy
  intro hxy
  have hyU := hx y hxy
  let z : Ω := ⟨y,hU hyU⟩
  have hz : u z ≠ ⊥ := by
    intro hz
    change u ⟨y,hU hyU⟩ = ⊥ at hz
    exact hy (by simp [gap, hyU, hz])
  have hcy := hub z (huk hyU)
  rw [← EReal.coe_toReal (hu.noTop z) hz, EReal.coe_le_coe_iff] at hcy
  have hgy : g y = C - (u z).toReal := by
    change (gap u C hU z.val).toReal = _
    rw [real_gap hu hU z hyU hz, ENNReal.toReal_ofReal (sub_nonneg.mpr hcy)]
  change heat B g s y ≤ mass B * g y + (∫ y, g y) * s^3
  rw [hgy]
  exact ht z (huk hyU) hz

end Hessian.Approx

namespace Hessian.TW2

/-- Admissible approximation on arbitrary open subsets of real coordinate space.
No prior Hessian measure, integrability, or submean assumption is used. -/
theorem approximation {n k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hΩ : IsOpen Ω) : Approximation k Ω := by
  intro u hu
  obtain ⟨hfin,hint⟩ := Approx.local_integrability hk hΩ hu
  refine ⟨hfin, hint, Approx.approx_of_gap_cone hΩ hu hfin hint ?_⟩
  intro U hU ho hl hi
  obtain ⟨K,hc,hlk,hkΩ⟩ := exists_compact_between hl hΩ hi
  obtain ⟨C,hub⟩ := Approx.compact_upper hu hc hkΩ
  have hcone := Approx.gap_cone hk hkn hΩ hu hfin hint U hU ho hl hi hc hlk hkΩ hub
  refine ⟨C, fun y hy => hub y (interior_subset (hlk (subset_closure hy))), ?_⟩
  intro i x hx
  let b := Mollification.bump n i
  refine hcone _ b.contDiff_normed b.hasCompactSupport_normed b.nonneg_normed x ?_
  intro y hy
  have h : x-y ∈ Function.support (b.normed volume) := hy
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h
  exact hx (mem_closedBall.mpr h.le)

end Hessian.TW2
