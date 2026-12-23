import Hessian.EstEnergy
import Hessian.EstScale

/-! The two estimates of Theorem 2.3 on Euclidean balls.
Constants are independent of the function, center, and radius. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

open Metric

lemma Input.lower (hu : Input k U u) {j : ℕ} (hj : j ≤ k) : Input j U u :=
  ⟨⟨hu.smooth.1,fun x hx => ⟨(hu.smooth.2 x hx).1,
    fun l h h' => (hu.smooth.2 x hx).2 l h (h'.trans hj)⟩⟩,hu.nonpos,hu.finite⟩

theorem local_mass {j : ℕ} (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input k (ball x (2*R)) u →
      mass j (ball x R) u ≤ C * R ^ ((n : ℝ) - 2*j) *
        (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j := by
  obtain ⟨C,hC,h⟩ := mass_bound_ball (mass_bound hj (hjk.trans hkn))
  exact ⟨C,hC,fun x R hR _ hu => h x R hR (hu.lower hjk)⟩

theorem local_weighted {j : ℕ} (hkn : k ≤ n) (hj : j+2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input k (ball x (2*R)) u →
      gradMass j 2 (ball x R) u ≤ C * R ^ ((n : ℝ) - 2*j - 2) *
        (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ (j+2) := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hj' : (j : ℝ)+2 ≤ k := by exact_mod_cast hj
  have hr : GradRange n k j 2 := by
    exact ⟨by norm_num, by nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]⟩
  have h := grad_bound_ball (gradient_bound (by omega) hkn (by omega) hr) hr.1
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_add, Real.rpow_natCast] using h

end TW2
