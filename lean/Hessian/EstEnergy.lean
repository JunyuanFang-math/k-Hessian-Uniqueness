import Hessian.EstWeighted
import Hessian.EstPoincare
import Hessian.EstParts
import Hessian.TW2Assembly

/-! The diagonal energy estimates in Hessian measures II, Section 4. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

theorem energy_inputs (hk : 2 ≤ k) (hkn : k ≤ n) : EnergyInputs n k :=
  ⟨energy_poincare hk, energy_parts hk hkn⟩

theorem energy_bound (hk : 2 ≤ k) (hkn : k ≤ n) {j m : ℕ} (h : j+(m+1) = k) :
    EnergyBound n k j (m+1) :=
  energy_diagonal (by omega) hkn (gradient_inputs hk hkn) (energy_inputs hk hkn) h

theorem energy_top (hk : 2 ≤ k) (hkn : k ≤ n) : EnergyBound n k (k-1) 1 :=
  theorem4_3_needed (by omega) hkn (gradient_inputs hk hkn) (energy_inputs hk hkn)

/-- In the transferred model the remaining analytic input to the
smooth limit argument is the comparison of two approximants. -/
theorem limit_of_comparison (hk : 2 ≤ k) (hkn : k ≤ n) {Ω : Domain n}
    (B : ComparisonArgument Ω (by omega : 1 ≤ k)) : SmoothLimit Ω (by omega : 1 ≤ k) := by
  have hm : ∀ j ≤ k, MassBound n j := by
    intro j hj
    by_cases h : 1 ≤ j
    · exact mass_bound h (hj.trans hkn)
    · rw [show j = 0 by omega]
      exact mass_zero
  intro u p hp
  exact theorem5_1_local _ hp (B hm (fun _ _ hj hr => gradient_bound hk hkn hj hr)
    (energy_top hk hkn) u p hp)

end TW2
