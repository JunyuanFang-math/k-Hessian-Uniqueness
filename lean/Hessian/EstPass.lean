import Hessian.EstLower
import Hessian.EstIntegrate
import Hessian.EstInduct

/-! Passage from the j-th to the (j+1)-st weighted difference. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

theorem gap_step (hkn : k ≤ n) : GapStep n k := by
  intro j hj U V hU hV
  obtain ⟨W,φ,D,hW,hc,hs,hf,hv,hD,hd⟩ := cutoff_exists hU hV
  let N := (n:ℝ)^3 * D + (n:ℝ)^3 + (j:ℝ) + 1
  have hN : 1 ≤ N := by unfold N; exact le_add_of_nonneg_left (by positivity)
  have hjN : (j:ℝ)+1 ≤ N := by unfold N; linarith [show 0 ≤ (n:ℝ)^3*D+(n:ℝ)^3 by positivity]
  have hdN : (n:ℝ)^3 * D ≤ N := by unfold N; linarith [show 0 ≤ (n:ℝ)^3+j by positivity]
  have hn : (n:ℝ)^3 ≤ N := by unfold N; linarith [show 0 ≤ (n:ℝ)^3 * D+j by positivity]
  refine ⟨W,hW,?_⟩
  intro q hq η hη
  obtain ⟨a,b,C,ha,hb,hab,hC,h⟩ := absorb_gap hq hN η hη
  refine ⟨C,hC,?_⟩
  intro u v hu hw
  have hj' : j < k := by omega
  have ht : ContDiffOn ℝ 2 (u-v) U := hu.1.sub hw.1
  have hsum := hu.add hw hU hkn
  have hf₁ := budget_cont hU hu.1 hw.1 j (by linarith : 0 < q)
  have hf₂ := mixGap_cont hU hu.1 hw.1 j
  have he : ContinuousOn (fun x => η * budget j q u v x + C * mixGap j u v x) U :=
    (continuousOn_const.mul hf₁).add (continuousOn_const.mul hf₂)
  have hg : ContinuousOn (gapMajor a b u v) U :=
    ((alpha_cd hb ht).continuousOn.add continuousOn_const).mul (speed_cont hU hu.1 hw.1)
  have hi := integrate_gap hkn hj' hU hV hW hsum hc hs hf hv hd _
    (gapField_cd a hb hU hsum.1 ht) (mixGap_cont hU hu.1 hw.1 (j+1)) he hg
    (fun x hx => ⟨mul_nonneg (abs_nonneg _) (F_nonneg_smooth hsum hx hj'),
      add_nonneg (mul_nonneg hη.le (budget_nonneg hkn hj' hU hu hw hx q))
        (mul_nonneg hC (mul_nonneg (abs_nonneg _) (F_nonneg_smooth hsum hx hj'.le)))⟩)
    (fun _ hx => gap_lower hkn hj' hU hu hw hx ha hb hab hn hjN h)
    (fun x _ => gap_major ha hb u v x)
    (fun _ hx => gap_error hkn hj' hU hu hw hx ha hb hη hn hdN h)
  rw [integral_add ((hW.int hf₁).const_mul η) ((hW.int hf₂).const_mul C),
    integral_const_mul, integral_const_mul] at hi
  exact hi

end TW2
