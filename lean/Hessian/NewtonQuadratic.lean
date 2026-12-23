import Hessian.NewtonPowers

/-! Quadratic form of the polarized Newton tensor from any decomposition
of the elementary symmetric polynomial as a finite sum of powers. -/

open Matrix Hessian.MatrixPart
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace Hessian.Newton

section General
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {j : ℕ}

theorem pol_sum {I : Type*} [Fintype I] (f : I → V → ℝ) (hf : ∀ i, ContDiff ℝ ω (f i))
    (A : Fin j → V) :
    pol j (fun X => ∑ i, f i X) A = ∑ i, pol j (f i) A := by
  simp only [pol, _root_.smul_apply,
    iteratedFDeriv_fun_sum_apply (f := f) (n := j) (x := 0)
      (fun i _ => ((hf i).of_le le_top).contDiffAt),
    _root_.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem pol_mul (c : ℝ) (f : V → ℝ) (hf : ContDiff ℝ ω f) (A : Fin j → V) :
    pol j (fun X => c * f X) A = c * pol j f A := by
  let L := c • ContinuousLinearMap.id ℝ ℝ
  change pol j (L ∘ f) A = _
  simp only [pol, _root_.smul_apply, L.iteratedFDeriv_comp_left
    (hf.contDiffAt (x := 0)) le_top]
  exact mul_left_comm _ _ (iteratedFDeriv ℝ j f 0 A)

theorem pol_comp (f : W → ℝ) (hf : ContDiff ℝ ω f) (L : V →L[ℝ] W) (A : Fin j → V) :
    pol j (f ∘ L) A = pol j f (fun b => L (A b)) := by
  simp only [pol, _root_.smul_apply, L.iteratedFDeriv_comp_right hf 0 le_top,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]

theorem pol_power (L : V →L[ℝ] ℝ) (A : Fin j → V) :
    pol j (fun X => L X ^ j) A = ∏ b, L (A b) := by
  let P := fun t : ℝ => t^j
  have hp : ContDiff ℝ ω P := contDiff_id.pow j
  rw [show (fun X => L X ^ j) = P ∘ L from rfl, pol_comp P hp L A]
  have he := (pol j P).map_smul_univ (fun b => L (A b)) (fun _ => 1)
  rw [pol_diag hp 1 (fun t _ => mul_pow t 1 j)] at he
  simpa [P] using he

end General

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] {j : ℕ}
local notation "M" => Matrix ι ι ℝ
variable {c : S → ℝ} {L : S → Matrix ι ι ℝ →ₗ[ℝ] ℝ}

theorem form_powers
    (h : ∀ X, MatrixPart.sigma X (j+1) = ∑ s, c s * (L s X)^(j+1))
    (X : M) (q : ι → ℝ) :
    newtonForm X q j =
      ((j+1 : ℕ) : ℝ) * ∑ s, c s * L s (vecMulVec q q) * (L s X)^j := by
  obtain ⟨a, ha⟩ := MatrixPart.sigma_affine X q (j+1)
  have h₁ := ha 1
  rw [one_smul, one_mul] at h₁
  rw [newtonForm_eq, h₁, add_sub_cancel_left, Finset.mul_sum]
  have hd : HasDerivAt (fun t : ℝ => MatrixPart.sigma (X + t • vecMulVec q q) (j+1)) a 0 := by
    simp_rw [ha]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (MatrixPart.sigma X (j+1)))
  apply hd.unique
  have h₀ := fun t : ℝ => h (X + t • vecMulVec q q)
  simp_rw [h₀, map_add, map_smul, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro s _
  have hs := (((((hasDerivAt_id' (0:ℝ)).mul_const (L s (vecMulVec q q))).const_add
    (L s X)).pow (j+1)).const_mul (c s))
  simp only [zero_mul, add_zero, one_mul, Nat.add_sub_cancel, Pi.pow_apply] at hs
  convert hs using 1
  ring

omit [DecidableEq ι] in
theorem dot_two_sum (q : ι → ℝ) (X : M) :
    q ⬝ᵥ (X *ᵥ q) = ∑ i, ∑ l, (q i * q l) * X i l := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem full_eval (A : Fin j → M) (q : ι → ℝ) :
    q ⬝ᵥ (full A *ᵥ q) = pol j (fun X : M => q ⬝ᵥ (tensor X j *ᵥ q)) A := by
  let f := fun (i l : ι) (X : M) => (q i * q l) * component j i l X
  have hf (i l : ι) : ContDiff ℝ ω (f i l) := contDiff_const.mul (analytic j i l)
  simp_rw [dot_two_sum]
  change _ = pol j (fun X => ∑ i, ∑ l, f i l X) A
  rw [pol_sum (fun i X => ∑ l, f i l X) (fun i => ContDiff.sum fun l _ => hf i l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pol_sum (f i) (hf i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (pol_mul _ _ (analytic j i l) A).symm

theorem full_form (A : Fin j → M) (ha : ∀ b, (A b)ᵀ = A b) (q : ι → ℝ) :
    q ⬝ᵥ (full A *ᵥ q) = pol j (fun X : M => newtonForm X q j) A := by
  let f := fun X : M => q ⬝ᵥ (tensor X j *ᵥ q)
  let g := fun X : M => newtonForm X q j
  have hf : ContDiff ℝ ω f := by
    unfold f
    simp_rw [dot_two_sum]
    exact ContDiff.sum fun i _ => ContDiff.sum fun l _ =>
      contDiff_const.mul (analytic j i l)
  have he : f ∘ sym = g ∘ sym := funext fun X => tensor_form (sym_symm X) q j
  have hm := congrArg (fun F => pol j F A) he
  have hm' := ((pol_comp f hf sym A).symm.trans hm).trans (pol_comp g (form_analytic q j) sym A)
  have hA : (fun b => sym (A b)) = A := funext fun b => sym_fixed (ha b)
  exact (full_eval A q).trans (((congrArg (fun B => pol j f B) hA.symm).trans hm').trans
    (congrArg (fun B => pol j g B) hA))

theorem full_quad
    (h : ∀ X, MatrixPart.sigma X (j+1) = ∑ s, c s * (L s X)^(j+1))
    (A : Fin j → M) (ha : ∀ b, (A b)ᵀ = A b) (q : ι → ℝ) :
    q ⬝ᵥ (full A *ᵥ q) =
      ((j+1 : ℕ) : ℝ) * ∑ s, c s * L s (vecMulVec q q) * ∏ b, L s (A b) := by
  let K (s : S) := (L s).toContinuousLinearMap
  let r (s : S) := c s * L s (vecMulVec q q)
  let g (s : S) (X : M) := r s * K s X ^ j
  have hg (s : S) : ContDiff ℝ ω (g s) := contDiff_const.mul ((K s).contDiff.pow j)
  rw [full_form A ha q]
  simp_rw [fun X => form_powers h X q]
  change pol j (fun X => ((j+1 : ℕ) : ℝ) * ∑ s, g s X) A = _
  rw [pol_mul _ _ (ContDiff.sum fun s _ => hg s), pol_sum g hg]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (pol_mul (r s) _ ((K s).contDiff.pow j) A).trans
    (congrArg (fun t => r s * t) (pol_power (K s) A))

theorem full_pos
    (h : ∀ X, MatrixPart.sigma X (j+1) = ∑ s, c s * (L s X)^(j+1))
    (A : Fin j → M) (ha : ∀ b, (A b)ᵀ = A b)
    (hp : ∀ q : ι → ℝ, 0 ≤ ∑ s, c s * L s (vecMulVec q q) * ∏ b, L s (A b)) :
    (full A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.IsHermitian.ext_iff.mpr fun i l => by
      rw [star_trivial]
      exact congrArg (fun X : M => X i l) (full_transpose A)
  intro q
  rw [star_trivial, full_quad h A ha q]
  exact mul_nonneg (by positivity) (hp q)

end Hessian.Newton
