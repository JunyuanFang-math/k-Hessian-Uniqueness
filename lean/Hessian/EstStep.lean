import Hessian.EstGap

/-! The one-step estimate used to control successive Hessian weights. -/
open MeasureTheory Set
noncomputable section
namespace TW2

def GapStep (n k : ℕ) : Prop :=
  ∀ {j : ℕ}, j + 2 ≤ k → ∀ {U V : Set (Space n)}, IsOpen U → Interior V U →
    ∃ W : Set (Space n), Interior W U ∧ ∀ q : ℝ, 2 < q → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, SmoothK k U u → SmoothK k U v →
        (∫ x in V, mixGap (j+1) u v x) ≤
          2 * (η * (∫ x in W, budget j q u v x) + C * (∫ x in W, mixGap j u v x))

end TW2
