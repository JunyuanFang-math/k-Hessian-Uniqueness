import Hessian.WindowSubmean
import Hessian.LipCost

/-! Mean estimates for localizing the point attaining the supremum. -/
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
private theorem scaled_mean {r R c : ℝ} {x : Y} {h : Y → ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hest : volume.real (ball x r) * c ≤ ∫ y in ball 0 R, |h y|) :
    r^N * c ≤ R^N * Liouville.mean volume h R := by
  have hV : 0 < (volume (ball (0 : Y) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace] at hest
  rw [Liouville.mean, Oscillation.normalized, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, Measure.addHaar_ball_of_pos volume 0 hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace]
  apply le_of_mul_le_mul_left _ hV
  calc
    _ = r^N * (volume (ball (0 : Y) 1)).toReal * c := by ring
    _ ≤ _ := hest
    _ = _ := by field_simp

omit [DecidableEq ι] in
theorem localize_min_bound {r R c : ℝ} {x : Y} {h : Y → ℝ}
    (hr : 0 < r) (hR : 0 < R) (hh : Continuous h) (hsub : ball x r ⊆ ball 0 R)
    (hl : ∀ y ∈ ball x r, c ≤ |h y|) :
    r^N * c ≤ R^N * Liouville.mean volume h R := by
  have hi : IntegrableOn (fun y => |h y|) (ball 0 R) volume :=
    (hh.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  apply scaled_mean (x := x) hr hR
  calc
    _ = ∫ _ in ball x r, c := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in ball x r, |h y| :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hi.mono_set hsub)
        measurableSet_ball hl
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ h => hsub h)

theorem localize_max_bound {R : ℝ} {x : Y} {h : Y → ℝ}
    (hk : 1 ≤ k) (hR : 0 < R) (hh : ContDiff ℝ ∞ h)
    (ha : ∀ y, Chain.Admissible k (D2 h y)) (hx : x ∈ closedBall 0 (2*R)) :
    h x ≤ 3^N * Liouville.mean volume h (3*R) := by
  have hsub : ball x R ⊆ ball 0 (3*R) := fun y hy =>
    mem_ball.mpr (by linarith [dist_triangle y x 0,mem_ball.mp hy,mem_closedBall.mp hx])
  have hi : IntegrableOn h (ball 0 (3*R)) volume :=
    (hh.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hw : window k x (R+1) h := fun y _ => ⟨hh.contDiffAt.of_le (by simp),ha y⟩
  have hest : volume.real (ball x R) * h x ≤ ∫ y in ball 0 (3*R), |h y| := by
    calc
      _ ≤ ∫ y in ball x R, h y := window_submean hk hw hR (lt_add_one R)
      _ ≤ ∫ y in ball x R, |h y| := integral_mono (hi.mono_set hsub) ((hi.mono_set hsub).abs)
        (fun y => le_abs_self _)
      _ ≤ _ := setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ h => hsub h)
  have hs := scaled_mean hR (by positivity) hest
  rw [mul_pow,mul_comm ((3 : ℝ)^N), mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (pow_pos hR _)

end Hessian.Reg.Perron
