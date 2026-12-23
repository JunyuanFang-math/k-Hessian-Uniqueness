import Hessian.BallMass
import Hessian.PairTail

/-! A bound for the positive part of the difference of two functions
with common boundary values, in terms of the mass of the subtracted function. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg
open TW2Bridge ClassicalBounds Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem pair_mass (hk : 2 ≤ k) (hkn : k ≤ N) (R : ℝ) (_hr : 0 < R) :
    ∃ L : ℝ, ∀ p w : Y → ℝ, smooth k R p → smooth k R w →
      (∀ y ∈ sphere 0 R, p y = w y) →
      IntegrableOn (op k p) (ball 0 R) volume →
      (∫ y in ball 0 R, max (w y - p y) 0)^k ≤ L * ∫ y in ball 0 R, op k p y := by
  let e := plane ι
  let Ω := e ⁻¹' ball 0 R
  have ho : IsOpen Ω := isOpen_ball.preimage e.continuous
  let j : Ω → Y := e ∘ Subtype.val
  have he : MeasurableEmbedding j :=
    e.toHomeomorph.measurableEmbedding.comp ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hm : MeasurePreserving j (dx Ω) (volume.restrict (ball 0 R)) :=
    ((plane_volume ι).restrict_preimage measurableSet_ball).comp
      (measurePreserving_subtype_coe ho.measurableSet)
  let _ : IsFiniteMeasure (dx Ω) := by
    constructor
    have ha := hm.measure_preimage_emb he univ
    rw [preimage_univ,Measure.restrict_apply_univ] at ha
    exact ha.trans_lt measure_ball_lt_top
  obtain ⟨C,hC⟩ := layer_bound (dx Ω) hk
  let b := (R^2+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let D := (2*b)^k * (Nat.choose N k : ℝ)
  have hD : 0 < D := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  refine ⟨C / D, ?_⟩
  intro p w hp hw hz hi
  have hk' : 1 ≤ k := by omega
  have hj (x : Ω) : j x ∈ ball 0 R := x.property
  have hdiff : ∀ x ∈ Ω, ContDiffAt ℝ 2 (p ∘ e) x := fun x hx =>
    ((hp.2.1.contDiffAt (isOpen_ball.mem_nhds (show e x ∈ ball 0 R from hx))).of_le
      (by simp)).comp x e.contDiff.contDiffAt
  have hadm : ∀ x ∈ Ω, closedCone k (hessian (p ∘ e) x) := by
    intro x hx
    rw [plane_d2]
    exact (hp.2.2 _ hx).2
  have hdiffw : ∀ x ∈ Ω, ContDiffAt ℝ 2 (w ∘ e) x := fun x hx =>
    ((hw.2.1.contDiffAt (isOpen_ball.mem_nhds (show e x ∈ ball 0 R from hx))).of_le
      (by simp)).comp x e.contDiff.contDiffAt
  have hadmw : ∀ x ∈ Ω, closedCone k (hessian (w ∘ e) x) := by
    intro x hx
    rw [plane_d2]
    exact (hw.2.2 _ hx).2
  have hid (x : Ω) : F k (p ∘ e) x.val = op k p (j x) := by
    rw [F,plane_d2]
    rfl
  have hint : Integrable (fun x : Ω => F k (p ∘ e) x.val) (dx Ω) := by
    simp_rw [hid]
    exact (hm.integrable_comp_emb he).mpr hi
  have hn : 0 ≤ ∫ x in ball 0 R, op k p x :=
    setIntegral_nonneg measurableSet_ball fun y hy => (hp.2.2 y hy).2 k hk' le_rfl
  have hc : ContinuousOn (fun y => max (w y - p y) 0) (closedBall 0 R) :=
    (hw.1.sub hp.1).sup (continuousOn_const (c := (0:ℝ)))
  have hjc : Continuous j := e.continuous.comp continuous_subtype_val
  have hg : Continuous (fun x : Ω => max (w (j x) - p (j x)) 0) :=
    hc.comp_continuous hjc (fun x => ball_subset_closedBall (hj x))
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 R).bddAbove_image hc
  rw [← hm.integral_comp he (fun y => max (w y - p y) 0),div_mul_eq_mul_div,mul_div_assoc]
  apply hC (fun x => max (w (j x) - p (j x)) 0) hg.measurable (fun _ => le_max_right _ _)
    ⟨B,fun x => hB ⟨j x,ball_subset_closedBall (hj x),rfl⟩⟩ _ (div_nonneg hn hD.le)
  intro t ht
  have hat := mul_pos ht hb
  have hzero : ∀ y ∈ sphere 0 R, (p - w) y = 0 := fun y hy => sub_eq_zero.mpr (hz y hy)
  have hq := pair_tail hk' hkn ho (p ∘ e) (w ∘ e) hdiff hadm hdiffw hadmw hint hat _
    (compact_below (hp.1.sub hw.1) hzero hat)
  have hd : -(t*b * (R^2+1)) = -t := by
    unfold b
    rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  have hs : {x : Ω | (p ∘ e) x.val - (w ∘ e) x.val < -t} =
      {x : Ω | t < max (w (j x) - p (j x)) 0} := by
    ext x
    change p (j x) - w (j x) < -t ↔ t < max (w (j x) - p (j x)) 0
    rw [lt_max_iff, or_iff_left (not_lt.mpr ht.le)]
    constructor <;> intro h <;> linarith
  rw [hd,hs] at hq
  simp_rw [hid] at hq
  rw [hm.integral_comp he (op k p)] at hq
  apply (le_div_iff₀ hD).mpr
  refine le_trans (le_of_eq ?_) hq
  unfold D
  rw [show 2 * (t*b) = t * (2*b) by ring,mul_pow]
  ring

end Hessian.Reg
