import Hessian.ApproxBound

/-! Passing from continuous minorants to the extended-valued function.
The scale is independent of the minorant and of the point of evaluation. -/

open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {B : Mat n}
local notation "X" => Point n
variable {Ω K U : Set (Point n)} {u : FieldOn Ω}

theorem ker_mul_integrable (hb : B.PosDef) {s : ℝ} (hs : 0 < s)
    {g : Point n → ℝ} (hg : Integrable g) (x : Point n) :
    Integrable (fun y => ker B s (x-y) * g y) := by
  refine hg.bdd_mul (c := 1 / s^n)
    ((ker_cont B s).comp (continuous_const.sub continuous_id')).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (ker_pos B hs _)]
  obtain ⟨c,hc,hc'⟩ := q_coercive hb
  have hq : 0 ≤ q B (x-y) := le_trans (by positivity) (hc' (x-y))
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sq_nonneg _))) (by positivity)

theorem heat_gap_bound (hΩ : IsOpen Ω) (hu : Phi k u) (hb : B.PosDef)
    (hp : ∀ A : Mat n, A.IsSymm → closedCone k A → 0 ≤ (B * A).trace)
    (hc : IsCompact K) (hi : K ⊆ Ω) {C : ℝ} (hub : ∀ y : Ω, y.val ∈ K → u y ≤ ↑C)
    (hU : U ⊆ Ω) (ho : IsOpen U) (hl : IsCompact (closure U)) (hlk : closure U ⊆ interior K)
    (hg : Integrable (fun y => (gap u C hU y).toReal)) (hgf : ∀ᵐ y ∂volume, gap u C hU y ≠ ∞) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Ω, x.val ∈ K → u x ≠ ⊥ →
    heat B (fun y => (gap u C hU y).toReal) s x.val ≤
      mass B * (C - (u x).toReal) + (∫ y, (gap u C hU y).toReal) * s^3 := by
  obtain ⟨δ,hδ,hbound⟩ := minorant_bound hΩ hu hb hp hc hi hub hl hlk
  obtain ⟨f,hf,ht⟩ := minorants_integral (gap_lsc hu.upper ho hU C) hgf
  have ht' : Tendsto (fun i => ∫ y, f i y) atTop (𝓝 (∫ y, (gap u C hU y).toReal)) := by
    simpa only [one_mul] using ht (fun _ => 1) continuous_const (by simpa only [one_mul] using hg)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with s hs hsδ
  intro x hx hfin
  have h : 0 < s := hs
  rw [heat_swap B _ h]
  apply le_of_tendsto_of_tendsto'
    (ht (fun y => ker B s (x.val-y)) ((ker_cont B s).comp (continuous_const.sub continuous_id'))
      (ker_mul_integrable hb h hg x.val))
    ((ht'.mul_const (s^3)).const_add (mass B * (C - (u x).toReal)))
  intro i
  obtain ⟨hc',hn',hle⟩ := hf i
  simpa only [heat_swap B _ h] using hbound s h (le_of_lt hsδ)
    hU subset_closure _ hc' hn' hle x hx hfin

end Hessian.Approx
