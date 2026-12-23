import Hessian.ApproxCone

/-! Nonnegative compactly supported convolutions preserve the admissible
cone on the whole space. Only the local estimates on a bounded window
containing the translated support are needed. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ}
local notation "X" => Point n

theorem global_convolution {u : FieldOn (univ : Set X)} {f ψ : X → ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u) (hn : ∀ x, u x ≤ 0)
    (hf : ∀ᵐ x ∂volume, u ⟨x,mem_univ _⟩ = (f x : EReal))
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hp : ∀ y, 0 ≤ ψ y) :
    ContDiff ℝ ∞ (ψ ⋆[lsmul ℝ ℝ,volume] f) ∧
      ∀ x, closedCone k (hessian (ψ ⋆[lsmul ℝ ℝ,volume] f) x) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : X)).mp hc.isCompact.isBounded
  obtain ⟨hfin,hint⟩ := local_integrability hk isOpen_univ hu
  rw [contDiff_iff_contDiffAt, ← forall_and]
  intro x
  let U := ball x (R + 1)
  have ho : IsOpen U := isOpen_ball
  have hl : IsCompact (closure U) :=
    (isCompact_closedBall x (R + 1)).closure_of_subset ball_subset_closedBall
  obtain ⟨K,hK,hUK,hKu⟩ := exists_compact_between hl isOpen_univ (subset_univ _)
  have hU := subset_univ U
  have hsupport (z : X) (hz : z ∈ ball x 1) (y : X) (hy : ψ (z-y) ≠ 0) : y ∈ U := by
    have h := hR (subset_tsupport ψ hy)
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h
    exact mem_ball.mpr ((dist_triangle y z x).trans_lt (add_lt_add h (mem_ball.mp hz)))
  let b := fun y => (gap u 0 hU y).toReal
  have ib : Integrable b :=
    (gap_integrable isOpen_univ hu hfin hint ho hl (subset_univ _) hU 0).1
  have he : (ψ ⋆[lsmul ℝ ℝ,volume] f) =ᶠ[𝓝 x]
      (fun z => 0 - (ψ ⋆[lsmul ℝ ℝ,volume] b) z) := by
    filter_upwards [ball_mem_nhds x zero_lt_one] with z hz
    rw [zero_sub, convolution_eq_swap, convolution_eq_swap, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    change ψ (z-y) * f y = -(ψ (z-y) * b y)
    by_cases h : ψ (z-y) = 0
    · simp [h]
    let w : (univ : Set X) := ⟨y,mem_univ _⟩
    have hneg : f y ≤ 0 := EReal.coe_nonpos.mp (hy.symm.le.trans (hn w))
    have hw : u w ≠ ⊥ := hy ▸ EReal.coe_ne_bot (f y)
    change ψ (z-y) * f y = -(ψ (z-y) * (gap u 0 hU w.val).toReal)
    rw [real_gap hu hU w (hsupport z hz y h) hw, show u w = _ from hy,
      EReal.toReal_coe, ENNReal.toReal_ofReal (sub_nonneg.mpr hneg)]
    ring
  constructor
  · have hb : ContDiff ℝ ∞ (ψ ⋆[lsmul ℝ ℝ,volume] b) :=
      hc.contDiff_convolution_left _ hs ib.locallyIntegrable
    exact (contDiff_const.sub hb).contDiffAt.congr_of_eventuallyEq he
  · rw [hessian_const_sub he]
    exact gap_cone hk hkn isOpen_univ hu hfin hint U hU ho hl (subset_univ _)
      hK hUK hKu (C := 0) (fun y _ => by simpa using hn y)
      ψ (hs.of_le (by simp)) hc hp x (hsupport x (mem_ball_self zero_lt_one))

end Hessian.Approx
