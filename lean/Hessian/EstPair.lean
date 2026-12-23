import Hessian.EstTensor
import Hessian.EstLinearFlux
import Hessian.EstNewton

/-! Lower bound for the Newton tensor paired with the derivative of
a regularized gradient power times the gradient. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

def pairD (j : ℕ) (u : FieldFn n) (A : Fin n → FieldFn n) (x : Space n) : ℝ :=
  ∑ i, ∑ l, tensor (hess u x) j i l * dir (basisVec i) (A l) x

def gradField (w u : FieldFn n) (l : Fin n) (x : Space n) := w x * dir (basisVec l) u x

lemma gradField_cd (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (l) : ContDiffOn ℝ 1 (gradField v u l) U :=
  hv.mul (dir_cd hU hu _)

lemma pair_gradField (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (j : ℕ) {x} (hx : x ∈ U) :
    pairD j u (gradField v u) x = v x * (((j:ℝ)+1) * F (j+1) u x) +
    ∑ i, ∑ l, tensor (hess u x) j i l * (dir (basisVec i) v x * dir (basisVec l) u x) := by
  have hsym : (hess u x).IsSymm := by
    ext i l
    exact (hu.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _
  rw [F, ← tensor_euler _ hsym, Finset.mul_sum, ← Finset.sum_add_distrib, pairD]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold gradField
  rw [dir_prod hU hv (dir_cd hU hu _) hx, dir_dir hU hu hx]
  ring

lemma F_nonneg_smooth (hu : SmoothK k U u) {x} (hx : x ∈ U) (hj : j ≤ k) :
    0 ≤ F j u x := by
  cases j with
  | zero => exact zero_le_one
  | succ j => exact (hu.2 x hx).2 _ (by omega) hj

def cost (n k j : ℕ) : ℝ :=
  ((n:ℝ) - k) / ((n:ℝ) * ((k:ℝ) - ((j:ℝ)+1)))

lemma cost_pos (hkn : k ≤ n) (hj : j + 1 < k) : 0 ≤ cost n k j := by
  have h : (j:ℝ)+1 < k := by exact_mod_cast hj
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn))
    (mul_nonneg (by positivity) (by linarith))

lemma cost_strict (hkn : k ≤ n) (hj : j + 1 < k)
    (hr : GradRange n k (j+1) p) : 0 < 1 - p * cost n k j := by
  have h : (j:ℝ)+1 < k := by exact_mod_cast hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [cost, ← mul_div_assoc, sub_pos]
  exact (div_lt_one (mul_pos hn (by linarith))).mpr (by simpa using hr.2)

lemma weighted_lower (hkn : k ≤ n) (hj : j + 1 < k)
    (hU : IsOpen U) (hu : SmoothK k U u) (he : 0 < ε) (hp : 0 ≤ p) {x} (hx : x ∈ U) :
    (((j:ℝ)+1) * (1 - p * cost n k j)) * (gp ε p u x * F (j+1) u x) ≤
      pairD j u (gradField (gp ε p u) u) x := by
  let w := fun i => dir (basisVec i) u x
  have ht := F_nonneg_smooth hu hx hj.le
  have hq := gs_pos he u x
  have hf := gp_pos he p u x
  have hsym := ((Hessian.TW2Bridge.cone_iff k _).mp (hu.2 x hx)).1
  have hh := newton_direction_upper (by omega) hkn hj hu hx w
  have h1 : ∑ i, w i ^ 2 ≤ gs ε u x := by rw [gs_sum]; exact le_add_of_nonneg_left he.le
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj' : (j:ℝ)+1 < k := by exact_mod_cast hj
  have hratio : (k:ℝ) * (n - (↑(j+1:ℕ):ℝ)) / (n * (k - (↑(j+1:ℕ):ℝ))) =
      1 + ((j:ℝ)+1) * cost n k j := by
    unfold cost
    push_cast
    have h := sub_pos.mpr hj'
    field_simp
    ring
  rw [hratio] at hh
  have hc := cost_pos hkn hj
  have hl : -(((j:ℝ)+1)*cost n k j) * F (j+1) u x * gs ε u x ≤
      ∑ i, ∑ l, tensor (hess u x) j i l * ((∑ r, hess u x i r * w r) * w l) := by
    rw [tensor_action _ hsym]
    apply le_trans (mul_le_mul_of_nonpos_left h1
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht))
    change _ ≤ F (j+1) u x * _ - _
    linarith only [hh]
  rw [pair_gradField hU hu.1 (gp_cd hU hu.1 he p) j hx]
  let c := p * gp ε p u x / gs ε u x
  calc
    _ = gp ε p u x * (((j:ℝ)+1) * F (j+1) u x) +
        c * (-(((j:ℝ)+1)*cost n k j) * F (j+1) u x * gs ε u x) := by
      unfold c
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_left hl (show 0 ≤ c by unfold c; positivity)).trans_eq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [dir_power hU hu.1 hx he]
      dsimp only [c,w]
      ring

end TW2
