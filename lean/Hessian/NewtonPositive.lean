import Hessian.NewtonBase

/-! The mixed Newton tensor is positive by superadditivity on the same cone.
Compare A and A+B after adding the same rank-one term of arbitrary size. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open Hessian.MatrixPart Hessian.ClassicalBounds
noncomputable section
namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "M" => Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ
local notation "N" => Fintype.card (Unit ⊕ ι)
variable {j k : ℕ} {A B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}

omit [DecidableEq ι] in
theorem adm_symm (ha : Adm k A) : Aᵀ = A := by
  ext i l
  obtain ⟨a,rfl⟩ := (idx ι).surjective i
  obtain ⟨b,rfl⟩ := (idx ι).surjective l
  exact congrArg (fun T => T a b) ha.1

theorem form_mono (mix : Chain.MixedPositivity N k) (hj : j < k)
    (ha : Adm k A) (hb : Adm k B) (p : J → ℝ) :
    newtonForm A p j ≤ newtonForm (A+B) p j := by
  rw [← Sigma.form_transport A (idx ι), ← Sigma.form_transport (A+B) (idx ι),
    ← Sigma.newton_eq, ← Sigma.newton_eq]
  change Chain.newton j (pull A) _ ≤ Chain.newton j (pull A + pull B) _
  let v := p ∘ idx ι
  let X := pull A
  let Y := pull B
  have h (s : ℝ) (hs : 0 ≤ s) : Hessian.sigma (j+1) X + s * Chain.newton j X v +
      Hessian.sigma (j+1) Y ≤ Hessian.sigma (j+1) (X+Y) + s * Chain.newton j (X+Y) v := by
    rw [← Chain.sigma_rank_one, ← Chain.sigma_rank_one, add_right_comm X]
    exact mix _ _ ((show Chain.Admissible k X from ha).add
      ((Chain.rank_admissible k v).smul hs) mix) hb _ (by omega) hj
  by_contra! hlt
  let a := Hessian.sigma (j+1) (X+Y) - Hessian.sigma (j+1) X - Hessian.sigma (j+1) Y
  let b := Chain.newton j X v - Chain.newton j (X+Y) v
  have hpos : 0 < b := sub_pos.mpr hlt
  let s := (|a|+1)/b
  have he : s * b = |a|+1 := div_mul_cancel₀ _ hpos.ne'
  have hle : s * b ≤ a := by
    unfold a b
    linarith only [h s (div_nonneg (by positivity) hpos.le)]
  linarith only [he,hle,le_abs_self a]

theorem dt_symm {α : Type*} [Fintype α] [DecidableEq α] (j : ℕ) (X Y : Matrix α α ℝ) :
    (DT j X Y).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i l
  rw [star_trivial]
  exact (diff j X Y l i).unique ((diff j X Y i l).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun Z => Z i l)
      (polar_symm (fun w => newtonForm (X + t • Y) w j))))

theorem positive (mix : Chain.MixedPositivity N k) (hj : j < k)
    (ha : Adm k A) (hb : Adm k B) : (S j A B).PosSemidef := by
  rw [S, LinearMap.smul_apply]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (dt_symm _ _ _)
  intro p
  rw [star_trivial]
  have h : HasDerivAt (fun t : ℝ => p ⬝ᵥ (tensor (A + t • B) j *ᵥ p))
      (p ⬝ᵥ (DT j A B *ᵥ p)) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun l _ =>
      (diff j A B i l).mul_const _)
  apply ge_of_tendsto (h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hc : Adm k (t • B) := Chain.Admissible.smul hb ht0.le
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr ht0.le)
  rw [tensor_form (adm_symm (adm_add mix ha hc)), tensor_form (adm_symm ha)]
  exact sub_nonneg.mpr (form_mono mix hj ha hc p)

/-- The differentiated tensor annihilates its rank-one direction. -/
theorem kill (hj : 1 ≤ j) (hjk : j < k) (hn : k ≤ N) (ha : Adm k A) (p : J → ℝ) :
    (DT j A (vecMulVec p p)) *ᵥ p = 0 := by
  cases j with
  | zero => omega
  | succ i =>
    rw [rank]
    have hc : A ∈ closure {X | cone (i+2) X} := by
      apply closure_mono (s := {X | cone k X}) _ (adm_closure hn ha)
      exact fun _ h => ⟨h.1, fun l hl => h.2 l (hl.trans hjk)⟩
    apply (dTensor_posSemidef p i hc).dotProduct_mulVec_zero_iff.mp
    rw [star_trivial, dTensor_form (adm_symm ha), linearized_eq, newtonForm_eq, newtonForm_eq]
    obtain ⟨d,h⟩ := MatrixPart.sigma_affine A p (i+1+1)
    have h1 := h 1
    have h2 := h 2
    rw [one_smul, one_mul] at h1
    rw [two_smul, ← add_assoc] at h2
    rw [h2, h1]
    ring
end Hessian.Newton
