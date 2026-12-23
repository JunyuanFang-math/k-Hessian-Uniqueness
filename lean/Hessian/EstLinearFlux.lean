import Hessian.EstFlux
import Hessian.EstMatrix

/-! The differential inequality behind the first weighted estimate.
The epsilon regularization also covers exponents between zero and one. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

def loss (n k : ℕ) : ℝ := ((n:ℝ) - k) / ((n:ℝ) * ((k:ℝ) - 1))

lemma loss_nonneg (hk : 2 ≤ k) (hkn : k ≤ n) : 0 ≤ loss n k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn))
    (mul_nonneg (by positivity) (by linarith))

lemma loss_strict (hk : 2 ≤ k) (hkn : k ≤ n)
    (hr : p * ((n:ℝ)-k) < (n:ℝ) * ((k:ℝ)-1)) : 0 < 1 - p * loss n k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [loss, ← mul_div_assoc, sub_pos]
  exact (div_lt_one (mul_pos hn (by linarith))).mpr hr

lemma flux_lower (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hu : SmoothK k U u)
    (he : 0 < ε) (hp : 0 ≤ p) {x} (hx : x ∈ U) :
    (1 - p * loss n k) * (gp ε p u x * F 1 u x) ≤
      ∑ i, dir (basisVec i) (fun y => gp ε p u y * dir (basisVec i) u y) x := by
  let w := fun i => dir (basisVec i) u x
  have hh := hess_direction_lower hk hkn hu hx w
  have ht : 0 ≤ F 1 u x := (hu.2 x hx).2 1 le_rfl (by omega)
  have hq := gs_pos he u x
  have hf := gp_pos he p u x
  have h1 : ∑ i, w i ^ 2 ≤ gs ε u x := by rw [gs_sum]; exact le_add_of_nonneg_left he.le
  have hb : -(loss n k) * F 1 u x * gs ε u x ≤
      ∑ i, ∑ j, hess u x i j * w i * w j := by
    apply le_trans (mul_le_mul_of_nonpos_left h1
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (loss_nonneg hk hkn)) ht))
    rwa [loss, ← neg_div]
  calc
    _ = p * gp ε p u x / gs ε u x * (-(loss n k) * F 1 u x * gs ε u x) +
        gp ε p u x * F 1 u x := by field_simp; ring
    _ ≤ _ := by
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
        (show 0 ≤ p * gp ε p u x / gs ε u x by positivity)) (gp ε p u x * F 1 u x))
      have heq : F 1 u x = ∑ i, hess u x i i := rfl
      rw [heq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [dir_prod hU (gp_cd hU hu.1 he p) (dir_cd hU hu.1 _) hx,
        dir_dir hU hu.1 hx, dir_power hU hu.1 hx he, mul_assoc, Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [w]
      ring

lemma flux_weighted (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hu : SmoothK k U u)
    (he : 0 < ε) (hp : 0 ≤ p) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W) (hf : ∀ x, 0 ≤ φ x)
    {D : ℝ} (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) :
    (1 - p * loss n k) * (∫ x in W, φ x * (gp ε p u x * F 1 u x)) ≤
      n * D * ∫ x in W, gp ε (p+1) u x := by
  let A := fun (i : Fin n) (z : Space n) => gp ε p u z * dir (basisVec i) u z
  have ha (i) : ContDiffOn ℝ 1 (A i) U :=
    (gp_cd hU hu.1 he p).mul (dir_cd hU hu.1 _)
  have hdc : ContinuousOn (fun z => (1-p*loss n k)*(gp ε p u z * F 1 u z)) U :=
    continuousOn_const.mul ((gp_cd hU hu.1 he p).continuousOn.mul (continuous_F hU hu.1 1))
  have bound (x : Space n) (_ : x ∈ U) (i : Fin n) : |A i x| ≤ gp ε (p+1) u x := by
    rw [gp_add he]
    unfold A
    rw [abs_mul, abs_of_pos (gp_pos he p u x)]
    exact mul_le_mul_of_nonneg_left (dir_gp he u x i) (gp_pos he _ _ _).le
  refine le_trans ?_ (flux_test hU hW hc hs hf hd A ha hdc
    (gp_cd hU hu.1 he _).continuousOn (fun _ hx => flux_lower hk hkn hU hu he hp hx) bound)
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _))

lemma power_derivative (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hu : SmoothK k U u)
    (he : 0 < ε) (hp : 0 ≤ p) {x} (hx : x ∈ U) (i : Fin n) :
    |dir (basisVec i) (gp ε (p+1) u) x| ≤
      ((p+1)*n) * (gp ε p u x * F 1 u x) := by
  have hq := gs_pos he u x
  have hf := gp_pos he p u x
  have hf1 := gp_pos he 1 u x
  have ht := gp_pos he (p+1) u x
  have hF : 0 ≤ F 1 u x := (hu.2 x hx).2 _ le_rfl (by omega)
  rw [dir_power hU hu.1 hx he, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : gp ε 1 u x * gp ε 1 u x = gs ε u x := by
    rw [← gp_add he, one_add_one_eq_two, gp_two]
  have hb : |∑ j, hess u x i j * dir (basisVec j) u x| ≤ n * (F 1 u x * gp ε 1 u x) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, F 1 u x * gp ε 1 u x := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hess_entry_le hk hkn hu hx i j) (dir_gp he u x j) (abs_nonneg _) hF
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ (p+1) * gp ε (p+1) u x / gs ε u x by positivity)).trans_eq
  rw [gp_add he]
  field_simp
  rw [sq, h1]

end TW2
