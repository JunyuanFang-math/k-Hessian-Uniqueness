import Hessian.NewtonFull
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A finite sum of powers for the elementary symmetric polynomial.
The coefficients may have either sign. Polarization of a product is proved
by extracting the linear coefficient in a binomial expansion. -/

open Matrix Hessian.MatrixPart
noncomputable section
namespace Hessian.Newton

theorem coeff_mem {E : Type*} [AddCommGroup E] [Module ℝ E] (W : Subspace ℝ E)
    (s : Finset ℕ) (a : ℕ → E)
    (h : ∀ t : ℝ, (∑ i ∈ s, (t ^ i) • a i) ∈ W) {k : ℕ} (hk : k ∈ s) :
    a k ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  have hz : (∑ i ∈ s, Polynomial.C (φ (a i)) * Polynomial.X ^ i) = 0 := by
    apply Polynomial.funext
    intro t
    have ht := (Submodule.mem_dualAnnihilator φ).mp hφ _ (h t)
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, map_sum,
      map_smul, smul_eq_mul, mul_comm] using ht
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) hz
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc

section Powers
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def powers (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (Set.range fun L : V →ₗ[ℝ] ℝ => fun A : V => (L A) ^ d)

theorem powers_mul {I : Type*} (s : Finset I) (K : I → V →ₗ[ℝ] ℝ)
    (k : ℕ) (L : V →ₗ[ℝ] ℝ) :
    (fun A : V => (L A) ^ k * ∏ i ∈ s, K i A) ∈ powers V (k + s.card) := by
  classical
  induction s using Finset.induction_on generalizing k L with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.card_empty, add_zero]
    exact Submodule.subset_span ⟨L, rfl⟩
  | @insert i s hi ih =>
    let a (m : ℕ) (A : V) := (K i A)^m * (L A)^(k + 1 - m) *
      ((k+1).choose m : ℝ) * ∏ b ∈ s, K b A
    have h (t : ℝ) : (∑ m ∈ Finset.range (k+2), (t^m) • a m) ∈
        powers V (k + 1 + s.card) := by
      have he : (∑ m ∈ Finset.range (k+2), (t^m) • a m) =
          (fun A : V => ((t • K i + L) A)^(k+1) * ∏ b ∈ s, K b A) := by
        funext A
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
          LinearMap.smul_apply, add_pow, Finset.sum_mul, mul_pow, a]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [he]
      exact ih (k+1) (t • K i + L)
    have h₁ := coeff_mem _ _ _ h (k := 1) (by simp)
    have heq : a 1 = ((k+1 : ℕ) : ℝ) •
        (fun A => L A ^ k * ∏ b ∈ insert i s, K b A) := by
      funext A
      simp only [a, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, Pi.smul_apply,
        smul_eq_mul, Finset.prod_insert hi]
      ring
    rw [heq] at h₁
    rw [Finset.card_insert_of_notMem hi, show k + (s.card + 1) = k + 1 + s.card by omega]
    exact (Submodule.smul_mem_iff _ (by positivity : ((k+1 : ℕ) : ℝ) ≠ 0)).mp h₁

theorem powers_prod {I : Type*} (s : Finset I) (K : I → V →ₗ[ℝ] ℝ) :
    (fun A : V => ∏ i ∈ s, K i A) ∈ powers V s.card := by
  simpa using powers_mul s K 0 0

theorem powers_sum {I : Type*} (s : Finset I) (f : I → V → ℝ) (d : ℕ)
    (h : ∀ i ∈ s, f i ∈ powers V d) :
    (fun A => ∑ i ∈ s, f i A) ∈ powers V d := by
  rw [← Finset.sum_fn]
  exact (powers V d).sum_mem h

theorem powers_repr {f : V → ℝ} {d : ℕ} (h : f ∈ powers V d) :
    ∃ (S : Type) (_ : Fintype S) (c : S → ℝ) (L : S → V →ₗ[ℝ] ℝ),
      ∀ A : V, f A = ∑ s, c s * (L s A)^d := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨Fin (Fintype.card ↥c.support), inferInstance, fun s => c (e s).val, fun s =>
    (e s).val, fun A => ?_⟩
  have hx := congrFun hc A
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
  rw [← hx, ← Finset.sum_attach]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

end Powers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

theorem sigma_mem_powers (d : ℕ) :
    (fun A : M => MatrixPart.sigma A d) ∈ powers M d := by
  simp only [MatrixPart.sigma, pencil, coeff_det_one_add_X_smul_eq_sum_minors]
  simp only [det_apply']
  refine powers_sum (V := M) _ _ _ fun s hs => powers_sum (V := M) _ _ _ fun π _ => ?_
  let K (i : ↥s) : M →ₗ[ℝ] ℝ := (entry (π i).val i.val).toLinearMap
  have hm := powers_prod Finset.univ K
  rw [Finset.card_univ, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2] at hm
  exact (powers M d).smul_mem ((Equiv.Perm.sign π : ℤ) : ℝ) hm

theorem sigma_powers (d : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (c : S → ℝ) (L : S → M →ₗ[ℝ] ℝ),
      ∀ A : M, MatrixPart.sigma A d = ∑ s, c s * (L s A)^d :=
  powers_repr (sigma_mem_powers d)

end Hessian.Newton
