import Hessian.RegSubmean
import Hessian.ClassicalBounds
import Hessian.EstClassicalMean
import Hessian.EstBalls
import Hessian.TW2Bridge

/-! The single-function estimates in the coordinates of the proportionality
argument. An orthonormal change of variables preserves balls, volume, and
the operator norm of the differential. -/
open MeasureTheory Filter Topology Set Metric
open Hessian.Growth
noncomputable section
namespace Hessian.ClassicalBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => EuclideanSpace ℝ (Unit ⊕ ι)
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "X" => TW2.Space (Fintype.card (Unit ⊕ ι))

private theorem changeBasis_grad (f : Y → ℝ) (x : X) :
    ‖fderiv ℝ (f ∘ changeBasis ι) x‖ ^ (2 : ℝ) =
      grad f (changeBasis ι x) ⬝ᵥ grad f (changeBasis ι x) := by
  let L := fderiv ℝ f (changeBasis ι x)
  have he : ‖fderiv ℝ (f ∘ changeBasis ι) x‖ = ‖L‖ := by
    change ‖fderiv ℝ (f ∘ (changeBasis ι).toContinuousLinearEquiv) x‖ = ‖L‖
    rw [(changeBasis ι).toContinuousLinearEquiv.comp_right_fderiv]
    exact L.opNorm_comp_linearIsometryEquiv (changeBasis ι)
  rw [he, Real.rpow_two, ← (InnerProductSpace.toDual ℝ Y).symm.norm_map L,
    EuclideanSpace.real_norm_sq_eq]
  simp only [coordinate, sq, dotProduct, grad, L]

omit [DecidableEq ι] in
private theorem changeBasis_int (g : Y → ℝ) (r : ℝ) :
    (∫ y in ball (0 : X) r, g (changeBasis ι y)) = ∫ y in closedBall 0 r, g y := by
  have h := (changeBasis ι).measurePreserving.restrict_preimage
    (show MeasurableSet (ball (0 : Y) r) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
  exact (h.integral_comp (changeBasis ι).toHomeomorph.measurableEmbedding g).trans
    (Cut.ball_eq_closed g r)

omit [DecidableEq ι] in
private theorem changeBasis_av (f : Y → ℝ) (r : ℝ) :
    TW2.size (ball 0 r) (f ∘ changeBasis ι) / volume.real (ball (0 : X) r) = av f r := by
  have hv : volume.real (ball (0 : X) r) = volume.real (closedBall (0 : Y) r) := by
    simpa only [setIntegral_one_eq_measureReal] using changeBasis_int (ι := ι) (fun _ => 1) r
  rw [av, setAverage_eq, hv, smul_eq_mul, div_eq_inv_mul]
  exact congrArg (_ * ·) (changeBasis_int (fun y => |f y|) r)

private theorem changeBasis_input {f : Y → ℝ} (hf : good k f) (r : ℝ) :
    TW2.Input k (ball 0 r) (f ∘ changeBasis ι) := by
  have hc := hf.two.comp (changeBasis ι).contDiff
  refine ⟨⟨hc.contDiffOn, ?_⟩, fun y _ => (hf.2.1 _).le,
    (hc.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall⟩
  intro y _
  rw [changeBasis_H, TW2Bridge.cone_iff]
  exact hf.2.2 _

/-- These are exactly the classical bounds used in the proportionality
argument. The dimension hypothesis ensures that the displayed powers
written with natural subtraction coincide with the dilation exponents. -/
theorem estimates (hk : 1 ≤ k) (hn : 2 * k ≤ N) : Estimates ι k := by
  have hkn : k ≤ N := by omega
  refine ⟨hkn, ?_, ?_, ?_⟩
  · intro l hl hlk
    obtain ⟨C,hC,h⟩ := TW2.local_mass hkn hl hlk
    refine ⟨C,hC,?_⟩
    intro f hf R hR
    have hm := h 0 R hR (changeBasis_input hf (2*R))
    have hp : R ^ ((N : ℝ) - 2*l) = R ^ (N - 2*l) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (show 2*l ≤ N by omega), Nat.cast_mul, Nat.cast_ofNat]
    rw [changeBasis_av, hp, TW2.mass] at hm
    simp_rw [changeBasis_F] at hm
    exact (changeBasis_int (F l f) R).symm.le.trans hm
  · intro l hl
    obtain ⟨C,hC,h⟩ := TW2.local_weighted hkn hl
    refine ⟨C,hC,?_⟩
    intro f hf R hR
    have hm := h 0 R hR (changeBasis_input hf (2*R))
    have hp : R ^ ((N : ℝ) - 2*l - 2) = R ^ (N - 2*l - 2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (show 2 ≤ N - 2*l by omega),
        Nat.cast_sub (show 2*l ≤ N by omega), Nat.cast_mul, Nat.cast_ofNat]
    rw [changeBasis_av, hp, TW2.gradMass] at hm
    simp_rw [changeBasis_F, changeBasis_grad] at hm
    exact (changeBasis_int (G2 l f) R).symm.le.trans hm
  · intro f hf r R hr hrR
    rw [← changeBasis_av f, ← changeBasis_av f]
    refine TW2.size_mean_mono (hf.two.comp (changeBasis ι).contDiff) ?_ ?_ hr hrR
    · intro z
      rw [changeBasis_F]
      exact hf.sign hk _
    · exact fun _ => (hf.2.1 _).le

end Hessian.ClassicalBounds
