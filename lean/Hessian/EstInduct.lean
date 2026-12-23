import Hessian.EstStep
import Hessian.EstBudget
import Hessian.EstCompare
import Hessian.EstTests
import Hessian.EstShift

/-! Convergence of the weighted differences on each interior window.
At each induction step the budget bound is fixed before the small parameter
is chosen. The lower order difference is then taken on the larger window. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2

variable {n k : ℕ} {U V : Set (Space n)} {w : ℕ → FieldFn n} {M : ℝ}

private lemma inputs_pair (hw : ∀ᶠ i in atTop, Input k U (w i) ∧ size U (w i) ≤ M) :
    ∀ᶠ z : ℕ × ℕ in atTop, (Input k U (w z.1) ∧ size U (w z.1) ≤ M) ∧
      (Input k U (w z.2) ∧ size U (w z.2) ≤ M) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hw
  exact eventually_atTop.mpr ⟨(m,m), fun _ hz => ⟨hm _ hz.1, hm _ hz.2⟩⟩

theorem mixGap_tendsto (hkn : k ≤ n) (h : GapStep n k) (hU : IsOpen U)
    (hw : ∀ᶠ i in atTop, Input k U (w i) ∧ size U (w i) ≤ M)
    (hd : Tendsto (fun z : ℕ × ℕ => ∫ x in U, |w z.1 x - w z.2 x|) atTop (𝓝 0))
    {j : ℕ} (hj : j + 1 ≤ k) (hV : Interior V U) :
    Tendsto (fun z : ℕ × ℕ => ∫ x in V, mixGap j (w z.1) (w z.2) x) atTop (𝓝 0) := by
  have hp := inputs_pair hw
  induction j generalizing V with
  | zero =>
    simp only [mixGap, F, minors, mul_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun z => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hp] with z hz
    exact setIntegral_mono_set (hz.1.1.finite.sub hz.2.1.finite).abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hx => hV.sub hx)
  | succ j ih =>
    obtain ⟨W,hW,hstep⟩ := h hj hU hV
    obtain ⟨q,B,hq,_,hbound⟩ := budget_bound hkn hj hU hW M
    have hi := ih (by omega) hW
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hp] with z hz
      apply ha.trans_le
      apply setIntegral_nonneg hV.isOpen.measurableSet
      intro x hx
      have hs := hz.1.1.smooth.add hz.2.1.smooth hU hkn
      exact mul_nonneg (abs_nonneg _) (F_nonneg_smooth hs (hV.sub hx) (by omega))
    · intro ε hε
      obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt (show 0 < ε / 4 by linarith) B
      obtain ⟨C,_,hC⟩ := hstep q hq η hη
      have hlow := hi.const_mul C
      rw [mul_zero] at hlow
      filter_upwards [hp,hlow.eventually_lt_const (show 0 < ε / 4 by linarith)] with z hz hlow'
      apply (hC _ _ hz.1.1.smooth hz.2.1.smooth).trans_lt
      have hb := hbound _ _ hz.1.1 hz.2.1 hz.1.2 hz.2.2
      have hsmall' := mul_le_mul_of_nonneg_left hb hη.le
      rw [mul_comm B] at hsmall
      linarith

theorem tests_of_gap (hk : 2 ≤ k) (hkn : k ≤ n) (h : GapStep n k) : InputTests n k := by
  intro U V hU hV w M hw hd φ hφ hs
  obtain ⟨C,_,hC⟩ := smooth_comparison hk hkn hU hV hφ hs
  have hi := (mixGap_tendsto hkn h hU hw hd (j := k-1) (by omega) hV).const_mul C
  rw [mul_zero] at hi
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨z,hz⟩ := eventually_atTop.mp ((inputs_pair hw).and (hi.eventually_lt_const hε))
  refine ⟨max z.1 z.2, fun i hi j hj => ?_⟩
  obtain ⟨⟨hi',hj'⟩,hsmall⟩ := hz (i,j)
    ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
  rw [Real.dist_eq]
  exact (hC _ _ hi'.1.smooth hj'.1.smooth).trans_lt hsmall

end TW2
