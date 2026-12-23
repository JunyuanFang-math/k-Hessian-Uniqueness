import Hessian.EstGap
import Hessian.Divergence

/-! The positive bilinear forms needed to compare two smooth approximations. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

open Matrix
def tap (j : ℕ) (A B : Mat n) := ∑ i, ∑ l, tensor A j i l * B i l

lemma tap_pos (hkn : k ≤ n) (hj : j < k) {A B : Mat n} (ha : Cone k A) (hb : Cone k B) :
    0 ≤ tap j A B := by
  have ha' : Hessian.Chain.Admissible k A := (Hessian.TW2Bridge.cone_iff k _).mp ha
  have hb' : Hessian.Chain.Admissible k B := (Hessian.TW2Bridge.cone_iff k _).mp hb
  have h := (Hessian.Newton.normalization j A B hb'.1).tendsto_slope_zero_right
  have he : tap j A B = (tensor A j * B).trace := by
    simp only [tap, trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show B l i = B i l from congrArg (fun M : Mat n => M i l) hb'.1]
  rw [he]
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs := hb'.smul ht'.le
  have hp := Hessian.ConeAddition.mixed hkn _ _ ha' hs (j+1) (by omega) hj
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr
    (le_trans (le_add_of_nonneg_right (hs.2 _ (by omega) hj)) hp))

lemma tap_diff (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U) (hu : SmoothK k U u)
    (hv : SmoothK k U v) {x} (hx : x ∈ U) :
    |tap j (hess (u+v) x) (hess (u-v) x)| ≤ ((j:ℝ)+1) * F (j+1) (u+v) x := by
  have h := (hu.add hv hU hkn).2 x hx
  have hs := ((Hessian.TW2Bridge.cone_iff k _).mp h).1
  have he : ((j:ℝ)+1) * F (j+1) (u+v) x =
      tap j (hess (u+v) x) (hess (u+v) x) := (tensor_euler _ hs j).symm
  have he' (A : Mat n) (hA : Cone k A) : |tap j A (hess (u-v) x)| ≤ tap j A (hess (u+v) x) := by
    have a := tap_pos hkn hj hA (hu.2 x hx)
    have b := tap_pos hkn hj hA (hv.2 x hx)
    rw [hess_sub hU hu.1 hv.1 hx, hess_add hU hu.1 hv.1 hx]
    simp only [tap, Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    unfold tap at a b
    exact abs_le.mpr ⟨by linarith only [a], by linarith only [b]⟩
  rw [he]
  exact he' _ h

def pairing (j : ℕ) (A : Mat n) (v w : FieldFn n) (x : Space n) :=
  ∑ i, ∑ l, tensor A j i l * (dir (basisVec i) v x * dir (basisVec l) w x)

lemma pairing_eq (j : ℕ) (A : Mat n) (v w : FieldFn n) (x : Space n) :
    pairing j A v w x = (fun i => dir (basisVec i) v x) ⬝ᵥ
      (tensor A j *ᵥ fun i => dir (basisVec i) w x) := by
  simp only [pairing, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


lemma pairing_bound (hkn : k ≤ n) (hj : j < k) {A : Mat n} (ha : Cone k A)
    {r : ℝ} (hr : 0 ≤ r) {x} (hv : ‖fderiv ℝ v x‖ ≤ r) :
    pairing j A v v x ≤ (n:ℝ)^3 * r^2 * minors j A := by
  have hm : 0 ≤ minors j A := by
    cases j with
    | zero => exact zero_le_one
    | succ j => exact ha.2 _ (by omega) hj.le
  calc
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, ((n:ℝ) * minors j A) * (r*r) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (tensor_entry_le hkn hj ha i l)
        (mul_le_mul ((dir_bound v x i).trans hv) ((dir_bound v x l).trans hv)
          (abs_nonneg _) hr) (by positivity) (by positivity)
    _ = _ := by simp; ring

lemma tensor_psd (hkn : k ≤ n) (hj : j < k) {A : Mat n} (ha : Cone k A) :
    (tensor A j).PosSemidef := by
  obtain ⟨hs,hc⟩ := (Hessian.TW2Bridge.cone_iff k A).mp ha
  rw [← Hessian.Newton.full_diag j A]
  exact Hessian.Newton.property_iii (hj.trans_le hkn) (fun _ => A) fun _ =>
    ⟨hs.eq,fun a ha' haj => hc a ha' (haj.trans hj)⟩

lemma pairing_cs (hkn : k ≤ n) (hj : j < k) {A : Mat n} (ha : Cone k A)
    (u v : FieldFn n) (x) : pairing j A u v x ^ 2 ≤
      pairing j A u u x * pairing j A v v x := by
  simp only [pairing_eq]
  exact Hessian.Divergence.psd_schwarz (tensor_psd hkn hj ha) _ _

lemma pairing_nonneg (hkn : k ≤ n) (hj : j < k) {A : Mat n} (ha : Cone k A)
    (u : FieldFn n) (x) : 0 ≤ pairing j A u u x := by
  rw [pairing_eq]
  exact Hessian.Divergence.form_nonneg (tensor_psd hkn hj ha) _

end TW2
