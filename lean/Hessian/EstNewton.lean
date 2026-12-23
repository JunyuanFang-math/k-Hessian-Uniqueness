import Hessian.EstMatrix

/-! A sharp directional bound for every lower Newton tensor. -/
open Matrix Finset Hessian.MatrixPart Hessian.ConeAddition
noncomputable section
namespace TW2
variable {n k l : ℕ} {U : Set (Space n)} {u : FieldFn n}
variable {x : Fin n → ℝ} {s : Finset (Fin n)}

/-- Deleting a larger coordinate decreases the quotient of successive
elementary symmetric functions, in cross-multiplied form. -/
private theorem pairwise_delete (x : Fin n → ℝ) (s : Finset (Fin n))
    (d : ℕ) {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    (x i - x j) * (E x (s.erase i) (d+2) * E x (s.erase j) (d+1) -
      E x (s.erase j) (d+2) * E x (s.erase i) (d+1)) ≤ 0 := by
  by_cases h : i = j
  · simp [h]
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm h,hj⟩
  have hij : i ∈ s.erase j := mem_erase.mpr ⟨h,hi⟩
  rw [deletion x hji (d+1), deletion x hij (d+1), deletion x hji d, deletion x hij d,
    erase_right_comm]
  have hsq := mul_le_mul_of_nonneg_left (newton_weak x ((s.erase j).erase i) d)
    (sq_nonneg (x i - x j))
  linarith only [hsq]

private theorem sum_pairwise (x a b : Fin n → ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, ∀ j ∈ s, (x i - x j) * (a i * b j - a j * b i) ≤ 0) :
    (∑ i ∈ s, x i * a i) * (∑ j ∈ s, b j) ≤
      (∑ i ∈ s, x i * b i) * (∑ j ∈ s, a j) := by
  have hsum : (∑ i ∈ s, ∑ j ∈ s, ((x i * a i) * b j + b i * (x j * a j))) ≤
      ∑ i ∈ s, ∑ j ∈ s, ((x i * b i) * a j + a i * (x j * b j)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    linarith only [h i hi j hj]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith only [hsum]

/-- Newton's inequality with the dimension-dependent factor. -/
theorem newton_sharp (x : Fin n → ℝ) (s : Finset (Fin n)) (a : ℕ) :
    ((s.card : ℝ) + 1 - a) * (a+1:ℕ) * E x s (a+2) * E x s a ≤
      ((s.card : ℝ) + 1 - (a+1:ℕ)) * a * E x s (a+1) * E x s (a+1) := by
  cases a with
  | zero => simp
  | succ d =>
    have h := sum_pairwise x (fun i => E x (s.erase i) (d+2))
      (fun i => E x (s.erase i) (d+1)) s (fun _ hi _ hj => pairwise_delete x s d hi hj)
    rw [← euler, trace_formula, ← euler, trace_formula] at h
    simp only [Nat.cast_succ] at h ⊢
    linarith only [h]

private def scaledQ (x : Fin n → ℝ) (s : Finset (Fin n)) (a : ℕ) :=
  (a : ℝ) * E x s (a+1) / E x s a

private theorem scaled_step {a : ℕ} (ha : 1 ≤ a) (h : Good x s a) :
    ((s.card : ℝ) + 1 - a) * scaledQ x s (a+1) ≤
      ((s.card : ℝ) + 1 - (a+1:ℕ)) * scaledQ x s a := by
  have hp : 0 < E x s a := by
    simpa only [Nat.sub_add_cancel ha] using h (a-1) (by omega)
  rw [scaledQ,scaledQ,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (h a le_rfl) hp]
  simpa only [mul_assoc] using newton_sharp x s a

private theorem scaled_compare (hl : 1 ≤ l) (hlk : l ≤ k) (hn : k ≤ s.card+1)
    (h : Good x s (k-1)) :
    ((s.card : ℝ) + 1 - l) * scaledQ x s k ≤
      ((s.card : ℝ) + 1 - k) * scaledQ x s l := by
  induction k, hlk using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih =>
    have hj' : (j:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show j ≤ s.card by omega)
    have hl' : (l:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have h₁ := scaled_step (a := j) (by omega) h
    have h₂ := ih (by omega) (fun a ha => h a (by omega))
    apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ) + 1 - j by linarith)
    have h₃ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ (s.card:ℝ) + 1 - l by linarith)
    have h₄ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (s.card:ℝ) + 1 - (j+1:ℕ) by rw [Nat.cast_succ]; linarith)
    linarith only [h₃,h₄]

private theorem deletion_upper (hk : 1 ≤ k) (hkn : k ≤ n) (hl : l < k)
    (hx : Good x univ k) (i : Fin n) :
    E x (univ.erase i) (l+1) ≤ ((k:ℝ)*(n-l:ℝ))/((n:ℝ)*(k-l:ℝ)) * E x univ (l+1) := by
  have hln : (l:ℝ) < (n:ℝ) := by exact_mod_cast (hl.trans_le hkn)
  have hlk : (l:ℝ) < (k:ℝ) := by exact_mod_cast hl
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hn (sub_pos.mpr hlk))]
  by_cases hl₀ : l = 0
  · subst l
    simp [mul_comm]
  let s := univ.erase i
  have hs : s.card + 1 = n := by
    simpa [s] using card_erase_add_one (mem_univ i)
  have hg : Good x s (k-1) := by
    intro a ha
    exact deletion_pos x (mem_univ i) a (fun j hj => hx j (by omega))
  have h := scaled_compare (show 1 ≤ l by omega) hl.le (by omega) hg
  rw [← Nat.cast_succ, show s.card.succ = n from hs] at h
  have hk' : 0 < E x s k := by
    simpa only [Nat.sub_add_cancel hk] using hg (k-1) le_rfl
  have hl' : 0 < E x s l := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ l by omega)] using hg (l-1) (by omega)
  have hzero : 0 < scaledQ x s k + k * x i := by
    rw [scaledQ, div_add' _ _ _ hk'.ne']
    apply div_pos _ hk'
    have hp := mul_pos (Nat.cast_pos.mpr hk : 0 < (k:ℝ)) (hx k le_rfl)
    rw [deletion x (mem_univ i) k] at hp
    linarith only [hp]
  have hmain : 0 ≤ ((n:ℝ)-k)*scaledQ x s l + ((n:ℝ)-l)*(k*x i) := by
    linarith only [mul_pos (sub_pos.mpr hln) hzero, h]
  rw [scaledQ, ← mul_div_assoc, div_add' _ _ _ hl'.ne'] at hmain
  have hm := (le_div_iff₀ hl').mp hmain
  rw [deletion x (mem_univ i) l]
  linarith only [hm]

private theorem open_upper {A : Mat n} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hl : l < k) (ha : cone k A) (p : Fin n → ℝ) :
    newtonForm A p l ≤ ((k:ℝ)*(n-l:ℝ))/((n:ℝ)*(k-l:ℝ)) * sigma A l * (p ⬝ᵥ p) := by
  obtain ⟨W,y,hW,_,hd⟩ := orthogonal_diag A ha.1
  have hq (j : ℕ) : E y univ (j+1) = sigma A j := by
    rw [diag_E, ← hd, rotate_sigma hW]
  have hy : Good y univ k := fun j hj => (hq j).symm ▸ ha.2 j hj
  rw [← rotate_form hW, hd, newtonForm_eq, ← hq, ← rotate_dot hW]
  have he := sigma_rank_diagonal y (W *ᵥ p) 1 l
  rw [one_smul, one_mul] at he
  rw [he, add_sub_cancel_left, dotProduct, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (deletion_upper hk hkn hl hy i) (sq_nonneg _)

/-- The largest eigenvalue of the l-th Newton tensor is bounded in terms of σ_l. -/
theorem newton_direction_upper_matrix (hk : 1 ≤ k) (hkn : k ≤ n) (hl : l < k)
    {A : Mat n} (ha : Cone k A) (p : Fin n → ℝ) :
    Hessian.Chain.newton l A p ≤
      ((k:ℝ)*(n-l:ℝ))/((n:ℝ)*(k-l:ℝ)) * minors l A * (∑ i, p i ^ 2) := by
  have hc := (Hessian.Sigma.admissible_iff (A := A) hkn).mp
    ((Hessian.TW2Bridge.cone_iff _ _).mp ha)
  rw [Hessian.Sigma.newton_eq, Hessian.TW2Bridge.minors_eq_sigma, Hessian.Sigma.sigma_eq]
  simp only [sq]
  exact closure_minimal (s := {B : Mat n | cone k B}) (t := {B : Mat n |
    newtonForm B p l ≤ ((k:ℝ)*(n-l:ℝ))/((n:ℝ)*(k-l:ℝ)) * sigma B l * (p ⬝ᵥ p)})
    (fun _ hB => open_upper hk hkn hl hB p)
    (isClosed_le (continuous_newtonForm p l) ((continuous_const.mul (continuous_sigma l)).mul
      continuous_const)) hc

theorem newton_direction_upper (hk : 1 ≤ k) (hkn : k ≤ n) {l : ℕ} (hl : l < k)
    (hu : SmoothK k U u) {x : Space n} (hx : x ∈ U) (p : Fin n → ℝ) :
    Hessian.Chain.newton l (hess u x) p ≤
      ((k:ℝ)*(n-l:ℝ))/((n:ℝ)*(k-l:ℝ)) * F l u x * (∑ i, p i ^ 2) :=
  newton_direction_upper_matrix hk hkn hl (hu.2 x hx) p

end TW2
