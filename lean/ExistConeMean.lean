import Hessian.MixedCone
import Hessian.UnitQuadratic
import Mathlib.Tactic.Module

/-! The level set σₖ ≥ 1 in the closed admissible cone is convex.
For the midpoint estimate it suffices to telescope the successive
elementary symmetric quotients and use the scalar arithmetic-geometric
mean inequality. We diagonalize the sum as in Hessian.MixedCone. -/
open Matrix
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {A B : Mat n}

namespace ConeMean
open MatrixPart ConeAddition Finset

theorem midpoint_sq_diag {x y : Point n} (hx : Good x univ k) (hy : Good y univ k) :
    (4:ℝ)^k * (E x univ (k+1) * E y univ (k+1)) ≤ E (x+y) univ (k+1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := (ConeAddition.add hx hy).1
    have hq : 4 * (Q x univ k * Q y univ k) ≤ Q (x+y) univ k ^ 2 := by
      apply le_trans _ ((sq_le_sq₀ (add_pos hx.pos hy.pos).le hz.pos.le).mpr
        (ConeAddition.add hx.lower hy.lower).2)
      nlinarith only [sq_nonneg (Q x univ k - Q y univ k)]
    have hp : 0 ≤ (4:ℝ)^k * (E x univ (k+1) * E y univ (k+1)) :=
      mul_nonneg (by positivity) (mul_nonneg (hx k (by omega)).le (hy k (by omega)).le)
    have hj := mul_le_mul hq (ih hx.lower hy.lower) hp (sq_nonneg _)
    have hE (v : Point n) (hv : Good v univ (k+1)) :
        E v univ (k+1+1) = Q v univ k * E v univ (k+1) :=
      (div_mul_cancel₀ _ (hv k (by omega)).ne').symm
    rw [hE x hx,hE y hy,hE (x+y) hz,pow_succ]
    convert hj using 1 <;> ring

theorem midpoint_sq (hA : cone k A) (hB : cone k B) :
    (4:ℝ)^k * (MatrixPart.sigma A k * MatrixPart.sigma B k) ≤
      MatrixPart.sigma (A+B) k ^ 2 := by
  obtain ⟨U,x,hU,_,hd⟩ := orthogonal_diag (A+B) (by rw [transpose_add,hA.1,hB.1])
  obtain ⟨ha,ha'⟩ := diagonal_bound (rotated hU hA)
  obtain ⟨hb,hb'⟩ := diagonal_bound (rotated hU hB)
  rw [rotate_sigma hU] at ha' hb'
  have h := (mul_le_mul_of_nonneg_left
    (mul_le_mul ha' hb' (hB.2 _ le_rfl).le (ha _ le_rfl).le) (by positivity : 0 ≤ (4:ℝ)^k)).trans
      (midpoint_sq_diag ha hb)
  rwa [← diag_add,← Matrix.add_mul,← Matrix.mul_add,hd,diag_diagonal,diag_E,← hd,
    rotate_sigma hU] at h

theorem strict (hkn : k ≤ n) (hA : Chain.Admissible k A) (h₁ : 1 ≤ Hessian.sigma k A) :
    cone k A := by
  refine ⟨hA.1,fun j hj => ?_⟩
  cases j with
  | zero => rw [Sigma.sigma_zero]; exact one_pos
  | succ l =>
    rw [← Sigma.sigma_eq]
    exact Reg.strict_lower_sigma hkn hA (one_pos.trans_le h₁) (by omega) hj

end ConeMean

/-- Arithmetic averaging preserves admissibility and unit lower density. -/
theorem cone_mean (hk : 1 ≤ k) (hkn : k ≤ n) (hA : Chain.Admissible k A)
    (hB : Chain.Admissible k B) (h₁ : 1 ≤ sigma k A) (h₂ : 1 ≤ sigma k B) :
    Chain.Admissible k ((1/2 : ℝ) • (A+B)) ∧ 1 ≤ sigma k ((1/2 : ℝ) • (A+B)) := by
  have ha := hA.add hB (ConeAddition.mixed hkn)
  refine ⟨ha.smul (by norm_num),?_⟩
  have h := ConeMean.midpoint_sq (ConeMean.strict hkn hA h₁) (ConeMean.strict hkn hB h₂)
  rw [← Sigma.sigma_eq,← Sigma.sigma_eq,← Sigma.sigma_eq] at h
  have hge : (2:ℝ)^k ≤ sigma k (A+B) := by
    apply (sq_le_sq₀ (by positivity) (ha.2 k hk le_rfl)).mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans h
  rw [Chain.sigma_smul,one_div,inv_pow,le_inv_mul_iff₀ (by positivity),mul_one]
  exact hge


/-- A closed midpoint-stable subset of a real topological vector space is
convex. Otherwise a gap in a segment would contain its own midpoint. -/
theorem ConeMean.convex_of_closed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} (hc : IsClosed S) (hm : ∀ p ∈ S, ∀ q ∈ S, (1/2 : ℝ) • (p+q) ∈ S) :
    Convex ℝ S := by
  intro a ha b hb t w ht hw he
  let q := fun r : ℝ => r • a + (1-r) • b
  have hq : Continuous q := by unfold q; fun_prop
  have ht1 : t ≤ 1 := by linarith
  have hclosed := hc.preimage hq
  have hz : (0:ℝ) ∈ q ⁻¹' S := by simpa [q] using hb
  have ho : (1:ℝ) ∈ q ⁻¹' S := by simpa [q] using ha
  obtain ⟨x,hx,hx'⟩ := (isCompact_Icc.inter_right hclosed).exists_isGreatest
    ⟨0,show (0:ℝ) ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩,hz⟩
  obtain ⟨y,hy,hy'⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    ⟨1,show (1:ℝ) ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩,ho⟩
  have h : (x+y)/2 ∈ q ⁻¹' S := by
    have e : q ((x+y)/2) = (1/2 : ℝ) • (q x + q y) := by unfold q; module
    rw [Set.mem_preimage,e]
    exact hm _ hx.2 _ hy.2
  suffices x = t by
    rw [show w = 1-t by linarith,← this]
    exact hx.2
  obtain ⟨hx₀,hxt⟩ := hx.1
  obtain ⟨hty,hy₁⟩ := hy.1
  rcases le_total ((x+y)/2) t with hl | hr
  · have := hx' (show (x+y)/2 ∈ _ from ⟨⟨by linarith,hl⟩,h⟩)
    linarith
  · have := hy' (show (x+y)/2 ∈ _ from ⟨⟨hr,by linarith⟩,h⟩)
    linarith

theorem cone_convex (hk : 1 ≤ k) (hkn : k ≤ n) :
    Convex ℝ {A : Mat n | Chain.Admissible k A ∧ 1 ≤ sigma k A} := by
  apply ConeMean.convex_of_closed
  · simp_rw [Sigma.admissible_iff hkn,Sigma.sigma_eq]
    exact isClosed_closure.inter (isClosed_le continuous_const (MatrixPart.continuous_sigma k))
  · intro A hA B hB
    exact cone_mean hk hkn hA.1 hB.1 hA.2 hB.2

end Hessian.Verified
