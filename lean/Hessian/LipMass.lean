import Hessian.LipMassLayer
import Hessian.LipMassPhi

/-! The comparison estimate for a continuous upper envelope and a smooth
admissible function with the same boundary values. Only the latter
function needs an integrable Hessian density. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- Variant of the pair estimate for a continuous competitor supported
from below at each interior point by a smooth admissible lower test. -/
theorem touch_mass (hk : 2 ≤ k) (hkn : k ≤ N) (R : ℝ) (_hr : 0 < R) :
    ∃ L : ℝ, ∀ p w : Y → ℝ, smooth k R p → ContinuousOn w (closedBall 0 R) →
      (∀ x ∈ ball (0:Y) R, ∃ p : Y → ℝ, ContDiffAt ℝ 2 p x ∧
        Chain.Admissible k (D2 p x) ∧ p x = w x ∧ ∀ᶠ z in 𝓝 x, p z ≤ w z) →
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
  let b := (R^2+1)⁻¹
  obtain ⟨L,hL⟩ := touch_layer hk hkn ho (by unfold b; positivity : 0 < b)
  refine ⟨L,?_⟩
  intro p w hp hw ht hz hi
  have hk' : 1 ≤ k := by omega
  have hj (x : Ω) : j x ∈ ball 0 R := x.property
  have hdiff (x : Ω) : ContDiffAt ℝ 2 p (e x.val) :=
    (hp.2.1.contDiffAt (isOpen_ball.mem_nhds (hj x))).of_le (by simp)
  have hφ : Phi k (liftField (p ∘ j)) := touch_phi hk' hkn hp.1 fun x hx =>
    ⟨p,(hp.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp),
      hp.2.2 x hx,rfl,Eventually.of_forall fun _ => le_rfl⟩
  have hc : ContinuousOn (fun y => max (w y - p y) 0) (closedBall 0 R) :=
    (hw.sub hp.1).sup (continuousOn_const (c := (0:ℝ)))
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 R).bddAbove_image hc
  have hjc : Continuous j := e.continuous.comp continuous_subtype_val
  have hn (y) (hy : y ∈ ball 0 R) : 0 ≤ op k p y := (hp.2.2 y hy).2 k hk' le_rfl
  rw [← hm.integral_comp he (fun y => max (w y - p y) 0)]
  refine hL (p ∘ j) (w ∘ j) hφ (touch_phi hk' hkn hw ht)
    (hc.comp_continuous hjc (fun x => ball_subset_closedBall (hj x)))
    ⟨B,fun x => hB ⟨j x,ball_subset_closedBall (hj x),rfl⟩⟩ ?_ _
    (setIntegral_nonneg measurableSet_ball hn) ?_
  · intro t ht'
    have hzero : ∀ y ∈ sphere 0 R, (p - w) y = 0 := fun y hy => sub_eq_zero.mpr (hz y hy)
    have hcompact := compact_below (hp.1.sub hw) hzero (mul_pos ht'
      (by unfold b; positivity : 0 < b))
    rw [show t*b * (R^2+1) = t by unfold b; rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]]
      at hcompact
    exact hcompact
  · have gp := hessian_graph hk' hkn ho hφ
    have hweak := gp.weak (fun _ => p ∘ e) (by
      constructor
      · intro K _
        simp [liftField, j, Function.comp_def]
      · intro K _
        refine Eventually.of_forall fun _ x _ => ⟨(hdiff x).comp x.val e.contDiff.contDiffAt,?_⟩
        rw [plane_d2]
        exact (hp.2.2 _ (hj x)).2)
    refine ((hweak.2 _ isOpen_univ).trans_eq (liminf_const _)).trans_eq ?_
    have hid (x : Ω) : F k (p ∘ e) x.val = op k p (j x) := by rw [F,plane_d2]; rfl
    simp only [smoothMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,hid]
    have hint : Integrable (fun x => op k p (j x)) (dx Ω) := (hm.integrable_comp_emb he).mpr hi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => hn _ (hj x)),hm.integral_comp he (op k p)]

end Hessian.Reg.Perron
