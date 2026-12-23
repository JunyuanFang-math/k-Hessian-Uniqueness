import Hessian.EstEnergy
import Hessian.EstMix

/-! Common weights for comparison. All fields are on the same open set. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

def speed (u v : FieldFn n) (x : Space n) :=
  ‖fderiv ℝ (u+v) x‖ + ‖fderiv ℝ (u-v) x‖

def mixGap (j : ℕ) (u v : FieldFn n) (x : Space n) :=
  |u x - v x| * F j (u+v) x

def budget (j : ℕ) (q : ℝ) (u v : FieldFn n) (x : Space n) :=
  F (j+1) (u+v) x + (1 + speed u v x ^ q + (u x - v x)^2) * F j (u+v) x

lemma speed_nonneg (u v : FieldFn n) (x) : 0 ≤ speed u v x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma speed_cont (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContinuousOn (speed u v) U :=
  (((hu.add hv).fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm).add
    (((hu.sub hv).fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm)

lemma mixGap_cont (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (j : ℕ) :
    ContinuousOn (mixGap j u v) U :=
  (hu.continuousOn.sub hv.continuousOn).abs.mul (continuous_F hU (hu.add hv) _)

lemma budget_cont (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (j : ℕ) {q : ℝ} (hq : 0 < q) : ContinuousOn (budget j q u v) U :=
  (continuous_F hU (hu.add hv) _).add
    (((continuousOn_const.add ((Real.continuous_rpow_const hq.le).comp_continuousOn
      (speed_cont hU hu hv))).add ((hu.continuousOn.sub hv.continuousOn).pow 2)).mul
      (continuous_F hU (hu.add hv) _))

lemma budget_nonneg (hkn : k ≤ n) (hj : j+1 ≤ k) (hU : IsOpen U)
    (hu : SmoothK k U u) (hv : SmoothK k U v) {x} (hx : x ∈ U) (q : ℝ) :
    0 ≤ budget j q u v x := by
  have hs := hu.add hv hU hkn
  exact add_nonneg (F_nonneg_smooth hs hx hj)
    (mul_nonneg (add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (speed_nonneg u v x) q))
      (sq_nonneg _)) (F_nonneg_smooth hs hx (by omega)))

end TW2
