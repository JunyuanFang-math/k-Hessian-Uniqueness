import Hessian.EstForm
import Mathlib.Analysis.Real.Pi.Bounds

/-! A test field for the difference of two approximants. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

variable {a b : ℝ}

def alpha (b t : ℝ) := Real.sqrt (t^2+b^2)
def beta (a b t : ℝ) := a*b*Real.arctan (t/b)

lemma alpha_ge (b t : ℝ) : |t| ≤ alpha b t := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma beta_bound (ha : 0 < a) (hb : 0 < b) (t : ℝ) : |beta a b t| ≤ 2*a*b := by
  have h : |Real.arctan (t/b)| ≤ 2 := abs_le.mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t/b), Real.pi_lt_four],
     by linarith [Real.arctan_lt_pi_div_two (t/b), Real.pi_lt_four]⟩
  unfold beta
  rw [abs_mul,abs_of_pos (mul_pos ha hb)]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos ha hb).le]

lemma alpha_deriv (hb : 0 < b) (t : ℝ) : HasDerivAt (alpha b) (t/alpha b t) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (b^2)).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  simp [alpha,Pi.pow_apply]
  ring

lemma beta_deriv (a : ℝ) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (beta a b) (a/(1+(t/b)^2)) t := by
  have h := (((hasDerivAt_id' t).div_const b).arctan).const_mul (a*b)
  convert h using 1
  · rfl
  field_simp

def gapField (a b : ℝ) (s t : FieldFn n) (l : Fin n) (x : Space n) :=
  alpha b (t x) * dir (basisVec l) s x + beta a b (t x) * dir (basisVec l) t x

variable {s t : FieldFn n}
lemma alpha_cd (hb : 0 < b) (ht : ContDiffOn ℝ 2 t U) :
    ContDiffOn ℝ 1 (alpha b ∘ t) U :=
  (((ht.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).pow 2).add
    (contDiffOn_const (c := b^2))).sqrt fun x _ => by dsimp; positivity

lemma beta_cd (a b : ℝ) (ht : ContDiffOn ℝ 2 t U) :
    ContDiffOn ℝ 1 (beta a b ∘ t) U :=
  contDiffOn_const.mul (((ht.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).div_const b).arctan)

lemma gapField_cd (a : ℝ) (hb : 0 < b) (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (ht : ContDiffOn ℝ 2 t U) (l) : ContDiffOn ℝ 1 (gapField a b s t l) U :=
  (gradField_cd hU hs (alpha_cd hb ht) l).add (gradField_cd hU ht (beta_cd a b ht) l)


lemma dir_chain (hU : IsOpen U) (ht : ContDiffOn ℝ 2 t U) {x} (hx : x ∈ U)
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (t x)) (i : Fin n) :
    dir (basisVec i) (f ∘ t) x = f' * dir (basisVec i) t x := by
  have h := (ht.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold dir
  rw [(hf.comp_hasFDerivAt x h.hasFDerivAt).fderiv]
  rfl

lemma gapField_pair (a : ℝ) (hb : 0 < b) (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (ht : ContDiffOn ℝ 2 t U) {x} (hx : x ∈ U) (j : ℕ) :
    pairD j s (gapField a b s t) x =
    alpha b (t x) * (((j:ℝ)+1) * F (j+1) s x) +
    (t x / alpha b (t x)) * pairing j (hess s x) t s x +
    beta a b (t x) * tap j (hess s x) (hess t x) +
    (a / (1+(t x/b)^2)) * pairing j (hess s x) t t x := by
  have hsym : (hess s x).IsSymm := by
    ext i l
    exact (hs.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _
  rw [F, ← tensor_euler _ hsym]
  simp only [pairD,pairing,tap,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h₁ := (gradField_cd hU hs (alpha_cd hb ht) l).contDiffAt (hU.mem_nhds hx)
  have h₂ := (gradField_cd hU ht (beta_cd a b ht) l).contDiffAt (hU.mem_nhds hx)
  have h : dir (basisVec i) (gapField a b s t l) x =
      dir (basisVec i) (gradField (alpha b ∘ t) s l) x +
      dir (basisVec i) (gradField (beta a b ∘ t) t l) x := by
    unfold dir
    change fderiv ℝ (gradField (alpha b ∘ t) s l + gradField (beta a b ∘ t) t l) x _ = _
    rw [fderiv_add (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))]
    rfl
  rw [h]
  unfold gradField
  rw [dir_prod hU (alpha_cd hb ht) (dir_cd hU hs _) hx,
    dir_prod hU (beta_cd a b ht) (dir_cd hU ht _) hx, dir_dir hU hs hx, dir_dir hU ht hx,
    dir_chain hU ht hx (alpha_deriv hb _),dir_chain hU ht hx (beta_deriv a hb _)]
  simp only [Function.comp_apply]
  ring
end TW2
