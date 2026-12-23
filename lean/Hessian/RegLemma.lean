import Hessian.RegDescent
import Hessian.RegLarge
import Hessian.EstGraph

/-! Proportionality for the manuscript's viscosity class and the Hessian
measure constructed from local smooth approximation. -/
open MeasureTheory Set
noncomputable section
namespace Hessian
open Reg
variable {n k : ℕ}
local notation "Ω" => (Set.univ : Set (Point n))

/-- In the range 2k ≤ n the proof uses the graph of G(u,v) alone. -/
theorem Reg.proportional_of_graph (hk : 1 ≤ k) (hn : 2*k ≤ n)
    {u v : FieldOn Ω} (hu : Phi k u) (hv : Phi k v)
    (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0)
    {μ : Measure Ω} (hg : HasHessian k (composite u v) μ)
    (hc : μ {x | ⊥ < u x + v x} = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c : EReal) * v x := by
  suffices h : ∀ m : ℕ, Fintype.card (Unit ⊕ Fin m) = n →
      ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c : EReal) * v x from
    h (n-1) (by simp; omega)
  intro m he
  subst n
  exact on_space (ι := Fin m) hk hn hu hv su sv hg hc

/-- Lemma 3.1, including (3.3) and the pointwise conclusion at every pole. -/
theorem Verified.lemma_3_1 (hk : 1 ≤ k) (hkn : k ≤ n)
    {u v : FieldOn Ω} (hu : PaperPhi k u) (hv : PaperPhi k v)
    (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0)
    (hc : hessianMeasure k (composite u v) {x | ⊥ < u x + v x} = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c : EReal) * v x := by
  rcases le_or_gt (2*k) n with hn | hn
  · have hu' := (paperPhi_iff hk hkn isOpen_univ).mp hu
    have hv' := (paperPhi_iff hk hkn isOpen_univ).mp hv
    have hg := hessian_graph hk hkn isOpen_univ (composite_phi hk hkn hu' hv' su sv)
    exact proportional_of_graph hk hn hu' hv' su sv hg hc
  · obtain ⟨a,ha,ea⟩ := constant_large hk hkn hn hu su
    obtain ⟨b,hb,eb⟩ := constant_large hk hkn hn hv sv
    refine ⟨a / b,div_pos_of_neg_of_neg ha hb,fun x => ?_⟩
    rw [ea,eb,← EReal.coe_mul,div_mul_cancel₀ _ hb.ne]

end Hessian
