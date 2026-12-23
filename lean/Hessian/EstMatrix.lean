import Hessian.TW2Green
import Hessian.TW2Bridge
import Hessian.MixedCone

/-! Matrix bounds for smooth k-convex functions. -/
open Matrix Finset Hessian.MatrixPart Hessian.ConeAddition
noncomputable section
namespace TW2
variable {n k : ℕ} {U : Set (Space n)} {u : FieldFn n}

/-- Averaging the coordinates other than i preserves the open cone. -/
private theorem average_except {x : Fin n → ℝ} (hn : 2 ≤ n) (hx : Good x univ k)
    (i : Fin n) :
    ∃ y : Fin n → ℝ, Good y univ k ∧ y i = x i ∧
      ∀ j ∈ univ.erase i, y j = (∑ a ∈ univ.erase i, x a) / ((n : ℝ) - 1) := by
  let c := ((n : ℝ) - 1)⁻¹
  let W : Mat n := Matrix.of fun a b =>
    if a = i then (if b = i then 1 else 0) else (if b = i then 0 else c)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hs : ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    simp
  have hsum (a : Fin n) : ∑ b, W a b = 1 := by
    by_cases ha : a = i
    · simp [W, ha]
    rw [← sum_erase_add _ _ (mem_univ i)]
    have he : ∑ b ∈ univ.erase i, W a b = ∑ _b ∈ univ.erase i, c := by
      exact sum_congr rfl fun b hb => by simp [W, ha, (mem_erase.mp hb).1]
    rw [he, sum_const, nsmul_eq_mul, hs]
    simp [W, ha, c, (sub_pos.mpr hn').ne']
  have hw : W ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, hsum, ?_⟩
    · have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr hn'.le)
      intro a b
      simp only [W, Matrix.of_apply]
      split_ifs <;> simp [hc]
    · intro a
      rw [← hsum a]
      exact sum_congr rfl fun b _ => by simp only [W, Matrix.of_apply]; split_ifs <;> rfl
  refine ⟨W *ᵥ x, (mixing hx hw).1, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, W]
  intro j hj
  have hj' := (mem_erase.mp hj).1
  rw [Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ i)]
  have he : ∑ b ∈ univ.erase i, W j b * x b = ∑ b ∈ univ.erase i, c * x b := by
    exact sum_congr rfl fun b hb => by simp [W, hj', (mem_erase.mp hb).1]
  rw [he, ← mul_sum]
  simp [W, hj', c, div_eq_mul_inv, mul_comm]

private theorem ev_lower {x : Fin n → ℝ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hx : Good x univ k) (i : Fin n) :
    -((n : ℝ) - k) / ((n : ℝ)*((k : ℝ)-1)) * ∑ a, x a ≤ x i := by
  obtain ⟨y,hy,hi,havg⟩ := average_except (hk.trans hn) hx i
  let s := univ.erase i
  let b := (∑ a ∈ s, x a) / ((n : ℝ) - 1)
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hn' : 1 < (n : ℝ) := hk'.trans_le (by exact_mod_cast hn)
  have hs : (s.card : ℝ) = (n : ℝ) - 1 := by
    rw [show s = univ.erase i from rfl, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega)]
    simp
  have he : (k : ℝ) * E y s (k+1) = b * (((n : ℝ) - k) * E y s k) := by
    rw [euler]
    calc
      _ = ∑ a ∈ s, b * E y (s.erase a) k :=
        sum_congr rfl fun a ha => by rw [havg a ha]
      _ = _ := by
        rw [← mul_sum]
        have h := trace_formula y s (k-1)
        rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one, hs,
          sub_sub_sub_cancel_right] at h
        rw [h]
  have hp : 0 < E y s k := by
    have h := deletion_pos y (mem_univ i) (k-1) (fun j hj => hy j (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hpos := mul_pos (show 0 < (k : ℝ) by linarith) (hy k le_rfl)
  rw [deletion y (mem_univ i) k, hi, mul_add, he] at hpos
  have hb : 0 < b * ((n : ℝ) - k) + k * x i := by
    apply pos_of_mul_pos_left _ hp.le
    linarith only [hpos]
  have hsum : b * ((n : ℝ)-1) + x i = ∑ a, x a := by
    rw [show b = _ from rfl, div_mul_cancel₀ _ (sub_pos.mpr hn').ne']
    exact sum_erase_add _ _ (mem_univ _)
  rw [← hsum, div_mul_eq_mul_div, div_le_iff₀
    (mul_pos (by linarith : 0 < (n : ℝ)) (sub_pos.mpr hk'))]
  linarith only [mul_pos hb (sub_pos.mpr hn')]

private theorem open_entry {A : Mat n} (hk : 2 ≤ k) (hA : cone k A)
    (i j : Fin n) : |A i j| ≤ A.trace := by
  obtain ⟨W,x,hW,hW',hd⟩ := orthogonal_diag A hA.1
  have hq (l : ℕ) : E x univ (l+1) = Hessian.MatrixPart.sigma A l := by
    rw [diag_E, ← hd, rotate_sigma hW]
  have hx : Good x univ k := fun l hl => (hq l).symm ▸ hA.2 l hl
  have htr : (∑ a, x a) = A.trace := by
    simpa [← Hessian.Sigma.sigma_eq, Hessian.Sigma.sigma_one, hq 1] using
      (euler x univ 1).symm
  have hs : 0 < A.trace := by
    rw [← Hessian.Sigma.sigma_one, Hessian.Sigma.sigma_eq]
    exact hA.2 _ (by omega)
  have hf : ∑ a, (x a)^2 ≤ A.trace^2 := by
    have h := euler x univ 2
    have ha (a : Fin n) : E x (univ.erase a) 2 = A.trace - x a := by
      have hdel := deletion x (mem_univ a) 1
      rw [hq, ← Hessian.Sigma.sigma_eq, Hessian.Sigma.sigma_one, E_one, mul_one] at hdel
      linarith
    simp only [ha, mul_sub, sum_sub_distrib, ← sum_mul, htr, ← sq] at h
    exact sub_nonneg.mp (h ▸ mul_nonneg (Nat.cast_nonneg (2:ℕ)) (hx 2 hk).le)
  have hsq : ∑ a, ∑ b, (A a b)^2 = ∑ a, (x a)^2 := by
    calc
      _ = (A * Aᵀ).trace := by simp [Matrix.trace, Matrix.mul_apply, sq]
      _ = (W * A * Wᵀ * (W * A * Wᵀ)).trace := by
        simp only [hA.1, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᵀ W, hW, Matrix.one_mul, Matrix.trace_mul_comm W,
          Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]
      _ = _ := by simp [hd, Matrix.trace, sq]
  apply le_of_sq_le_sq _ hs.le
  rw [sq_abs]
  refine le_trans ?_ (hsq.le.trans hf)
  exact (single_le_sum (f := fun b => (A i b)^2) (fun b _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (fun a _ => sum_nonneg fun b _ => sq_nonneg (A a b)) (mem_univ i))

theorem hess_entry_le (hk : 2 ≤ k) (hkn : k ≤ n) (hu : SmoothK k U u)
    {x : Space n} (hx : x ∈ U) (i j : Fin n) : |hess u x i j| ≤ F 1 u x := by
  have h := (Hessian.TW2Bridge.cone_iff k _).mp (hu.2 x hx)
  have hc := (Hessian.Sigma.admissible_iff (A := hess u x) hkn).mp h
  refine closure_minimal (s := {A : Mat n | cone k A})
    (t := {A : Mat n | |A i j| ≤ A.trace}) (fun _ hA => open_entry hk hA i j)
    (isClosed_le (continuous_id.matrix_elem i j).abs continuous_id.matrix_trace) hc

private theorem open_direction {A : Mat n} (hk : 2 ≤ k) (hkn : k ≤ n) (ha : cone k A)
    (p : Fin n → ℝ) :
    -((n : ℝ) - k) / ((n : ℝ)*((k : ℝ)-1)) * A.trace * (∑ i, p i ^ 2) ≤
      ∑ i, ∑ j, A i j * p i * p j := by
  obtain ⟨W,x,hW,_,hd⟩ := orthogonal_diag A ha.1
  have hq (l : ℕ) : E x univ (l+1) = Hessian.MatrixPart.sigma A l := by
    rw [diag_E, ← hd, rotate_sigma hW]
  have hx : Good x univ k := fun l hl => (hq l).symm ▸ ha.2 l hl
  have htr : (∑ a, x a) = A.trace := by
    simpa [← Hessian.Sigma.sigma_eq, Hessian.Sigma.sigma_one, hq 1] using
      (euler x univ 1).symm
  have hn : (∑ a, p a ^ 2) = ∑ a, ((W *ᵥ p) a) ^ 2 := by
    simp only [sq]
    change p ⬝ᵥ p = (W *ᵥ p) ⬝ᵥ (W *ᵥ p)
    rw [← vecMul_transpose W p, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      hW, one_mulVec]
  have he : (∑ i, ∑ j, A i j * p i * p j) = (W *ᵥ p) ⬝ᵥ (diagonal x *ᵥ (W *ᵥ p)) := by
    rw [← hd, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one,
      ← vecMul_transpose W p, ← dotProduct_mulVec, mulVec_mulVec,
      ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he, hn, ← htr, mul_sum, dotProduct]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  exact (mul_le_mul_of_nonneg_right (ev_lower hk hkn hx i) (sq_nonneg _)).trans_eq (by ring)

/-- Sharp directional lower bound in the closed k-Hessian cone. -/
theorem hess_direction_lower (hk : 2 ≤ k) (hkn : k ≤ n) (hu : SmoothK k U u)
    {x : Space n} (hx : x ∈ U) (p : Fin n → ℝ) :
    -((n : ℝ) - k) / ((n : ℝ)*((k : ℝ)-1)) * F 1 u x * (∑ i, p i ^ 2) ≤
      ∑ i, ∑ j, hess u x i j * p i * p j := by
  have h := (Hessian.TW2Bridge.cone_iff k _).mp (hu.2 x hx)
  have hc := (Hessian.Sigma.admissible_iff (A := hess u x) hkn).mp h
  refine closure_minimal (s := {A : Mat n | cone k A}) (t := {A : Mat n |
    -((n : ℝ) - k) / ((n : ℝ)*((k : ℝ)-1)) * A.trace * (∑ i, p i ^ 2) ≤
      ∑ i, ∑ j, A i j * p i * p j}) (fun _ hA => open_direction hk hkn hA p)
    (isClosed_le ?_ ?_) hc
  · exact (continuous_const.mul continuous_id.matrix_trace).mul continuous_const
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem i j).mul continuous_const).mul continuous_const

end TW2
