import Hessian.NewtonBase

/-! Divergence cancellation by polarization of the rank-one kernel identity. -/
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open Hessian.MatrixPart Hessian.ClassicalBounds
noncomputable section
namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

variable (D : ι → Matrix ι ι ℝ →ₗ[ℝ] ℝ)

def coeff (i a b : ι) := D i (vecMulVec (Pi.single a 1) (Pi.single b 1))

set_option maxHeartbeats 900000 in
theorem six (hk : ∀ p, ∑ i, p i * D i (vecMulVec p p) = 0) (i a b : ι) :
    coeff D i a b + coeff D i b a + coeff D a i b + coeff D a b i +
    coeff D b i a + coeff D b a i = 0 := by
  let x : ι → ℝ := Pi.single i 1
  let y : ι → ℝ := Pi.single a 1
  let z : ι → ℝ := Pi.single b 1
  have h1 := hk (x+y+z)
  have h2 := hk (x+y)
  have h3 := hk (x+z)
  have h4 := hk (y+z)
  have h5 := hk x
  have h6 := hk y
  have h7 := hk z
  simp only [x,y,z, Pi.add_apply, add_vecMulVec, vecMulVec_add, map_add,
    add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2 h3 h4 h5 h6 h7
  unfold coeff
  linarith only [h1,h2,h3,h4,h5,h6,h7]

section Permutation
variable (H : ι → Matrix ι ι ℝ)
local notation "R" => ι → ι → ι → ℝ
def pair (F : R) := ∑ i, ∑ a, ∑ b, H i a b * F i a b

omit [DecidableEq ι] in
theorem swap1 (h : ∀ i a b, H i a b = H a i b) (F : R) :
    pair H (fun i a b => F a i b) = pair H F := by
  unfold pair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by rw [h]

omit [DecidableEq ι] in
theorem swap2 (h : ∀ i a b, H i a b = H i b a) (F : R) :
    pair H (fun i a b => F i b a) = pair H F := by
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h]

theorem contraction (hk : ∀ p, ∑ i, p i * D i (vecMulVec p p) = 0)
    (h₁ : ∀ i a b, H i a b = H a i b) (h₂ : ∀ i a b, H i a b = H i b a) :
    ∑ i, D i (H i) = 0 := by
  let F := coeff D
  have h : pair H (fun i a b => F i a b + F i b a + F a i b + F a b i +
      F b i a + F b a i) = 0 := by
    simp only [pair,F,six D hk,mul_zero,Finset.sum_const_zero]
  have e : ∑ i, D i (H i) = pair H F := by
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => rw [coord (H i)]
    simp only [map_sum, map_smul, smul_eq_mul, F, coeff]
  rw [e]
  simp only [pair, mul_add, Finset.sum_add_distrib] at h
  have e1 := swap1 H h₁ F
  have e2 := swap2 H h₂ F
  have e3 := swap1 H h₁ (fun i a b => F i b a)
  have e4 := swap2 H h₂ (fun i a b => F a i b)
  have e5 := swap1 H h₁ (fun i a b => F b i a)
  unfold pair at e1 e2 e3 e4 e5 ⊢
  linarith only [e1,e2,e3,e4,e5,h]

end Permutation
end Hessian.Newton
