import Hessian.SpaceScale
import Hessian.Conditional

/-! The classical Dirichlet input for Lemma 4.3 on the unit ball. -/
open Metric Set
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean Zoom

/-- Classical existence with smooth boundary values and right-hand side one. -/
structure ClassicalBall (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop where
  unit : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f →
    ∃ p, smooth k 1 p ∧ (∀ y ∈ sphere 0 1, p y = f y) ∧ ∀ y ∈ ball 0 1, op k p y = 1

/-- Rescaling the boundary values and the solution reduces the problem
on any ball with positive constant data to the normalized case. -/
theorem ClassicalBall.dirichlet {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (B : ClassicalBall ι k) (hk : 1 ≤ k) :
    ∀ R : ℝ, 0 < R → ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 < c →
      ∃ p, smooth k R p ∧ (∀ y ∈ sphere 0 R, p y = f y) ∧ ∀ y ∈ ball 0 R, op k p y = c := by
  intro R hR f hf c hc
  let a := c ^ (k : ℝ)⁻¹
  let t := R⁻¹ ^ 2 / a
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have ht : 0 < t := by unfold t; positivity
  have hscale : (R⁻¹ ^ 2 / t)^k = c := by
    rw [show R⁻¹ ^ 2 / t = a by unfold t; field_simp]
    exact Real.rpow_inv_natCast_pow hc.le (by omega)
  obtain ⟨u,hu,hb,he⟩ := B.unit (fun z => f (R • z) * t)
    (by fun_prop)
  have hi : MapsTo (fun z : Space ι => R⁻¹ • z) (ball 0 R) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR,
      inv_mul_lt_iff₀ hR,mul_one] using hz
  have hj : MapsTo (fun z : Space ι => R⁻¹ • z) (closedBall 0 R) (closedBall 0 1) := by
    intro z hz
    simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR,
      inv_mul_le_iff₀ hR,mul_one] using hz
  refine ⟨change 0 R⁻¹ t 0 u, ⟨?_,?_,?_⟩,?_,?_⟩
  · unfold change
    simp only [zero_add,add_zero]
    exact (hu.1.comp (by fun_prop) hj).div_const t
  · unfold change
    simp only [zero_add,add_zero]
    exact (hu.2.1.comp (by fun_prop) hi).div_const t
  · intro y hy
    apply change_cone (inv_pos.mpr hR) ht
    rw [zero_add]
    exact hu.2.2 _ (hi hy)
  · intro y hy
    have hs : R⁻¹ • y ∈ sphere (0 : Space ι) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR,
        ← dist_zero_right y,mem_sphere.mp hy,inv_mul_cancel₀ hR.ne']
    rw [change,zero_add,add_zero,hb _ hs,smul_inv_smul₀ hR.ne',mul_div_cancel_right₀ _ ht.ne']
  · intro y hy
    rw [change_op,zero_add,he _ (hi hy),mul_one,hscale]

end Hessian.Reg
