import ExistUnit
import ExistPolynomial

/-! Polynomial solvability on the unit ball suffices for the measure
problem on every Euclidean ball. The affine change of variables preserves
the degree bounds for both polynomials. -/
open Set Filter Topology Metric
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n k : ℕ}

namespace Poisson

/-- Pullback by a translation and a dilation preserves each polynomial space. -/
theorem P_affine {m : ℕ} {u : Point n → ℝ} (hu : u ∈ P n m) (a : Point n) (r : ℝ) :
    u ∘ (fun y => a + r • y) ∈ P n m := by
  let A := fun y : Point n => a + r • y
  have hbase (v : Point n → ℝ) (hv : v ∈ P n 1) : v ∘ A ∈ P n 1 := by
    rw [P,pow_one] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | ⟨i,rfl⟩
      · exact P_const n 1 1
      · exact (P n 1).add_mem (P_const n 1 (a i)) ((P n 1).smul_mem r (P_coord i))
    | zero => exact (P n 1).zero_mem
    | add _ _ _ _ hx hy => exact (P n 1).add_mem hx hy
    | smul c _ _ hx => exact (P n 1).smul_mem c hx
  induction m generalizing u with
  | zero =>
    rw [P,pow_zero,Submodule.mem_one] at hu
    obtain ⟨c,rfl⟩ := hu
    exact P_const n 0 c
  | succ m ih =>
    have hpow : P n (m+1) = P n m * P n 1 := by simp [P,pow_succ]
    rw [hpow] at hu
    exact Submodule.mul_induction_on hu
      (fun _ hx y hy => P_mul (ih hx) (hbase y hy))
      (fun _ _ hx hy => (P n (m+1)).add_mem hx hy)

end Poisson

/-- Classical solvability for polynomial data on the Euclidean unit ball.
The density is strictly positive on the closed ball. -/
def PolynomialUnit (n k : ℕ) : Prop :=
  let U := coord n '' ball 0 1
  ∀ f g : Point n → ℝ, ∀ m l : ℕ, f ∈ Poisson.P n m → g ∈ Poisson.P n l →
    (∀ x ∈ closure U, 0 < f x) → ClassicalBallData k U f g

theorem polynomial_balls_of_unit (hk : 1 ≤ k) (hkn : k ≤ n) (h : PolynomialUnit n k) :
    PolynomialBalls n k := by
  intro a r hr D f g m l hf hg hp
  have hs : ClassicalBallData k D f g := by
    apply classical_rescale k a hr f g
    intro U A hA
    have hg' : (fun y => g (A y) / r^2) ∈ Poisson.P n l := by
      have he : (fun y => g (A y) / r^2) = (r^2)⁻¹ • (g ∘ A) := by
        funext y
        rw [Pi.smul_apply,smul_eq_mul,Function.comp_apply,div_eq_mul_inv,mul_comm]
      rw [he]
      exact (Poisson.P n l).smul_mem _ (Poisson.P_affine hg (coord n a) r)
    exact h (f ∘ A) _ m l (Poisson.P_affine hf (coord n a) r) hg'
      (fun x hx => hp _ (hA hx))
  obtain ⟨p,hp',he,ht⟩ := hs
  obtain ⟨ha,hm⟩ := classical_density hk hkn (Poisson.open_ball a r) hp' he
  exact ⟨_,hp'.continuousOn.domRestrict,ha,hm,ht⟩

end Hessian.Verified
