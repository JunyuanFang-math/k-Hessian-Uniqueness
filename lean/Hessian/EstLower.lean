import Hessian.EstVector
import Hessian.EstAbsorb

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

variable {a b N η q C : ℝ}

lemma gap_scalar_lower (ha : 0 < a) (hb : 0 < b) (hab : 2*a*b*N ≤ η)
    {t X Z T L J P : ℝ} (hj : 1 ≤ J) (hj' : J ≤ N) (hl : 0 ≤ L)
    (ht : |T| ≤ J*L) (he : |Z| - a / (1+(t/b)^2) * X ≤ P) :
    |t| * L - (η * L + P) ≤
    alpha b t * (J*L) + (t / alpha b t)*Z + beta a b t*T + a / (1+(t/b)^2) * X := by
  have hα : 0 < alpha b t := by unfold alpha; positivity
  have h₁ := mul_le_mul (alpha_ge b t) (le_mul_of_one_le_left hl hj) hl hα.le
  have h₂ : -(t / alpha b t * Z) ≤ |Z| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hα]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hα).mpr (alpha_ge _ _))
  have h₃ : -(beta a b t*T) ≤ η*L := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (beta_bound ha hb t) ht (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 2*a*b)).trans hab) hl
  linarith only [he,h₁,h₂,h₃]

def gapMajor (a b : ℝ) (u v : FieldFn n) (x : Space n) :=
  (alpha b ((u-v) x) + 2*a*b) * speed u v x

lemma gap_major (ha : 0 < a) (hb : 0 < b) (u v : FieldFn n) (x : Space n) (l : Fin n) :
    |gapField a b (u+v) (u-v) l x| ≤ gapMajor a b u v x := by
  have hα : 0 ≤ alpha b ((u-v) x) := Real.sqrt_nonneg _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hα,gapMajor,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((dir_bound _ x _).trans (le_add_of_nonneg_right (norm_nonneg _))) hα)
    (mul_le_mul (beta_bound ha hb _)
      ((dir_bound _ x _).trans (le_add_of_nonneg_left (norm_nonneg _))) (abs_nonneg _) (by positivity))

def Absorb (q N η a b C : ℝ) : Prop :=
  ∀ (r t X Y Z H : ℝ), 0 ≤ r → 0 ≤ H → 0 ≤ X → 0 ≤ Y →
    X ≤ N*r^2*H → Y ≤ N*r^2*H → Z^2 ≤ X*Y →
    |Z| - (a / (1+(t/b)^2)) * X + N*((Real.sqrt (t^2+b^2) + 2*a*b)*r)*H ≤
      (η * (1+r^q+t^2) + C * |t|)*H


lemma gap_lower (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U) (hu : SmoothK k U u)
    (hv : SmoothK k U v) {x} (hx : x ∈ U) (ha : 0 < a) (hb : 0 < b)
    (hab : 2*a*b*N ≤ η) (hN : (n:ℝ)^3 ≤ N) (hjN : (j:ℝ)+1 ≤ N)
    (h : Absorb q N η a b C) :
    mixGap (j+1) u v x - (η * budget j q u v x + C * mixGap j u v x) ≤
      pairD j (u+v) (gapField a b (u+v) (u-v)) x := by
  have hs := hu.add hv hU hkn
  obtain ⟨hr,hH,hX,hY,hX',hY',hZ⟩ := pairing_bounds hkn hj hU hu hv hx hN
  have hn : 0 ≤ N := le_trans (by positivity) hN
  have ht := h _ (u x - v x) _ _ _ _ hr hH hX hY hX' hY' hZ
  have he := le_trans (le_add_of_nonneg_right (by positivity :
    0 ≤ N*((Real.sqrt ((u x-v x)^2+b^2)+2*a*b)*speed u v x)*F j (u+v) x)) ht
  have h₁ := gap_scalar_lower ha hb hab (le_add_of_nonneg_left (Nat.cast_nonneg j))
    hjN (F_nonneg_smooth hs hx hj) (tap_diff hkn hj hU hu hv hx) he
  rw [gapField_pair (t := u-v) a hb hU hs.1 (hu.1.sub hv.1) hx,Pi.sub_apply]
  unfold mixGap budget
  linarith! only [h₁]

lemma gap_error (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U) (hu : SmoothK k U u)
    (hv : SmoothK k U v) {x} (hx : x ∈ U) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hN : (n:ℝ)^3 ≤ N) {D : ℝ} (hd : (n:ℝ)^3 * D ≤ N)
    (h : Absorb q N η a b C) :
    (n:ℝ)^3 * D * (gapMajor a b u v x * F j (u+v) x) ≤
    η * budget j q u v x + C * mixGap j u v x := by
  have hs := hu.add hv hU hkn
  have hr := speed_nonneg u v x
  have hH := F_nonneg_smooth hs hx hj.le
  have hn : 0 ≤ N := le_trans (by positivity) hN
  have ht := h _ (u x - v x) 0 0 0 _ hr hH le_rfl le_rfl (by positivity) (by positivity) (by simp)
  simp only [abs_zero,mul_zero,sub_zero,zero_add] at ht
  have hm : 0 ≤ gapMajor a b u v x := by unfold gapMajor alpha; positivity
  refine (mul_le_mul_of_nonneg_right hd (mul_nonneg hm hH)).trans ?_
  unfold gapMajor alpha mixGap budget
  rw [Pi.sub_apply]
  linarith only [ht,mul_nonneg hη.le (F_nonneg_smooth hs hx hj)]
end TW2
