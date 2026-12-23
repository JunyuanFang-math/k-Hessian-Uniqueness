import Hessian.RegMean
import Hessian.RegChart

/-! Strict negativity and the upper bound for normalized radial means. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Reg
variable {n k : ℕ}
local notation "X" => TW2.Space n
local notation "D" => closedBall (0 : TW2.Space n) 1
variable {f : TW2.Space n → ℝ} {u : FieldOn (Set.univ : Set (Point n))}

def mass (n : ℕ) (r : ℝ) := ∫ z in closedBall (0 : TW2.Space n) 1, TW2.transition.q r z

theorem mean_neg (hi : LocallyIntegrable f volume) (hn : ∀ᵐ y ∂volume, f y < 0)
    {r : ℝ} (hm : 0 < mass n r) (x : X) {t : ℝ} (ht : 0 < t) :
    TW2.meanAt r f x t < 0 := by
  let g := fun z : X => TW2.transition.q r z * f (x + t • z)
  have hneg : ∀ᵐ z ∂volume.restrict D, f (x + t • z) < 0 :=
    ae_restrict_of_ae (scaled_ae hn x ht)
  have hg : g ≤ᵐ[volume.restrict D] 0 :=
    hneg.mono fun z hz => mul_nonpos_of_nonneg_of_nonpos (TW2.weight_nonneg r z) hz.le
  refine lt_of_le_of_ne (integral_nonpos_of_ae hg) ?_
  intro he
  have hz : (fun z => -g z) =ᵐ[volume.restrict D] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (wt_integrable hi r x ht).neg).mp ?_
    · exact hg.mono fun z h => neg_nonneg.mpr h
    · change (∫ z in D, -g z) = 0
      rw [integral_neg, neg_eq_zero]
      exact he
  apply hm.ne'
  have hw : (TW2.transition.q r : X → ℝ) =ᵐ[volume.restrict D] 0 := by
    filter_upwards [hz,hneg] with z hz' hneg'
    change -(TW2.transition.q r z * f (x + t • z)) = 0 at hz'
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz')).resolve_right hneg'.ne
  exact (integral_congr_ae hw).trans (integral_zero _ _)

/-- When the scale is small the whole averaging ball lies in a strict sublevel. -/
theorem mean_upper (hu : Phi k u) (hf : ∀ᵐ y ∂volume, u (whole n y) = (f y : EReal))
    (hi : LocallyIntegrable f volume) {r : ℝ} (hm : 0 < mass n r)
    (x : X) {b : ℝ} (hb : u (whole n x) < ↑b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (mass n r)⁻¹ * TW2.meanAt r f x t < b := by
  obtain ⟨a, ha, hab⟩ := EReal.exists_between_coe_real hb
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp
    ((hu.upper.comp (whole n).continuous).isOpen_preimage (a : EReal)) x ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht ht'
  have ht0 : 0 < t := ht
  have hl : TW2.meanAt r f x t ≤ mass n r * a := by
    rw [mass, ← integral_mul_const]
    refine integral_mono_ae (wt_integrable hi r x ht0)
      (((TW2.transition.cq r).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (scaled_ae hf x ht0)] with z hz he
    have hx : u (whole n (x + t • z)) < ↑a :=
      hd (closedBall_subset_ball ht' (scale_mem x ht0.le le_rfl hz))
    rw [he] at hx
    exact mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp hx).le (TW2.weight_nonneg r z)
  exact (inv_mul_lt_iff₀ hm).mpr (hl.trans_lt
    (mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hab) hm))

end Hessian.Reg
