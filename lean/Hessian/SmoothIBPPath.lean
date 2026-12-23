import Hessian.SmoothIBP
import Hessian.NewtonDiv
import Hessian.IntegrationLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Hessian.SmoothIBP
variable {n j : ℕ}
local notation "X" => Point n
local notation "ι" => Fin n
local notation "M" => Mat n

def trPair (A B : M) : ℝ := ∑ i, ∑ l, A i l * B i l

theorem sigma_smooth (j : ℕ) : ContDiff ℝ 2 (sigma (n := n) j) := by
  have he : sigma (n := n) j = fun A => MatrixPart.sigma A j := funext (Sigma.sigma_eq j)
  rw [he]
  exact Newton.sigma_smooth j

def unitM (i l : ι) : M := vecMulVec (Pi.single i 1) (Pi.single l 1)

theorem entry_two (j : ℕ) (A : M) (i l : ι) :
    (2 : ℝ) * MatrixPart.tensor A j i l =
      fderiv ℝ (sigma (j+1)) A (unitM i l) + fderiv ℝ (sigma (j+1)) A (unitM l i) := by
  let L := fderiv ℝ (sigma (j+1)) A
  have h (p : X) : MatrixPart.newtonForm A p j = L (vecMulVec p p) := by
    rw [← Sigma.newton_eq]
    exact (ClassicalBounds.along ((sigma_smooth _).differentiable
      (by norm_num) A) (vecMulVec p p)).deriv
  simp only [MatrixPart.tensor, MatrixPart.polar, Matrix.of_apply, h, add_vecMulVec,
    vecMulVec_add, map_add, unitM, L]
  ring

/-- First variation in every symmetric direction, using the same normalization
as the Newton tensors in Proposition 2.4 and Lemma 2.5. -/
theorem first_variation (j : ℕ) (A B : M) (hB : Bᵀ = B) :
    fderiv ℝ (sigma (j+1)) A B = trPair (MatrixPart.tensor A j) B := by
  let L := fderiv ℝ (sigma (j+1)) A
  have e : L B = ∑ i, ∑ l, L (unitM i l) * B i l := by
    conv => lhs; rw [Newton.coord B]
    simp only [map_sum, map_smul, smul_eq_mul, unitM, mul_comm]
  have e' : L B = ∑ i, ∑ l, L (unitM l i) * B i l := by
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      congrArg (fun z => L (unitM i l) * z) (congrArg (fun N : M => N l i) hB)
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  change 2 * L B = _
  refine (two_mul (L B)).trans ((congrArg₂ (· + ·) e e').trans ?_)
  simp only [trPair, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    by rw [← mul_assoc, entry_two, add_mul]

theorem mixed (j : ℕ) (hm : Chain.MixedPositivity n (j+1))
    {A B : Mat n} (ha : Chain.Admissible (j+1) A) (hb : Chain.Admissible (j+1) B) :
    0 ≤ trPair (MatrixPart.tensor A j) B := by
  rw [← first_variation j A B hb.1]
  have h := ClassicalBounds.along ((sigma_smooth (n := n) (j+1)).differentiable
    (by norm_num) A) B
  apply ge_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h' := hb.smul (show 0 ≤ t from le_of_lt ht)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr
    ((le_add_of_nonneg_right (h'.2 (j+1) (by omega) le_rfl)).trans
      (hm _ _ ha h' _ (by omega) le_rfl)))


def segment (A B : M) (t : ℝ) := A + t • (B - A)
def coeff (j : ℕ) (a b : X → ℝ) (i l : ι) (x : X) (t : ℝ) :=
  MatrixPart.tensor (segment (hessian a x) (hessian b x) t) j i l
def avg (j : ℕ) (a b : X → ℝ) (i l : ι) (x : X) :=
  ∫ t in Icc (0:ℝ) 1, coeff j a b i l x t

theorem segment_deriv (j : ℕ) (A B : M) (hA : Aᵀ = A) (hB : Bᵀ = B) (t : ℝ) :
    HasDerivAt (fun s => sigma (j+1) (segment A B s))
      (trPair (MatrixPart.tensor (segment A B t) j) (B - A)) t := by
  have e : (B-A)ᵀ = B-A := by rw [transpose_sub, hA, hB]
  rw [← first_variation j _ _ e]
  have h : HasDerivAt (segment A B) (B-A) t := by
    have hh := (((hasDerivAt_id' t).smul_const (B-A)).const_add A)
    rw [one_smul] at hh
    exact hh
  exact ((sigma_smooth _).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h

theorem coeff_cont (j : ℕ) (a b : X → ℝ) (i l : ι) (x : X) :
    Continuous (coeff j a b i l x) :=
  (Newton.smooth j i l).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem avg_lin (j : ℕ) (a b f : X → ℝ) (x : X) :
    lin (avg j a b) f x = ∫ t in Icc (0:ℝ) 1,
      trPair (MatrixPart.tensor (segment (hessian a x) (hessian b x) t) j) (hessian f x) := by
  let g := fun i l t => coeff j a b i l x t * hessian f x i l
  have c (i l : ι) : Continuous (g i l) := (coeff_cont j a b i l x).mul continuous_const
  unfold lin avg
  change _ = ∫ t in Icc (0:ℝ) 1, ∑ i, ∑ l, g i l t
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun l _ => (c i l).integrableOn_Icc)]
    exact Finset.sum_congr rfl fun l _ => (integral_mul_const _ _).symm
  · exact fun i _ => (continuous_finsetSum _ (fun l _ => c i l)).integrableOn_Icc

variable {a b ψ : Point n → ℝ} {K : Set (Point n)}
theorem hess_diff (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : X) :
    hessian (b-a) x = hessian b x - hessian a x := by
  have e : fderiv ℝ (b-a) = fderiv ℝ b - fderiv ℝ a :=
    funext fun y => fderiv_sub (hb.differentiable (by norm_num) y)
      (ha.differentiable (by norm_num) y)
  have hua := (ha.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hub := (hb.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  ext i l
  simp [hessian, e, fderiv_sub hub hua]

theorem avg_linearization (j : ℕ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : X)
    (hA : (hessian a x)ᵀ = hessian a x) (hB : (hessian b x)ᵀ = hessian b x) :
    F (j+1) b x - F (j+1) a x = lin (avg j a b) (b-a) x := by
  have hc : Continuous (fun t => trPair
      (MatrixPart.tensor (segment (hessian a x) (hessian b x) t) j) (hessian b x - hessian a x)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      (coeff_cont j a b i l x).mul continuous_const
  rw [avg_lin, hess_diff ha hb, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => segment_deriv j _ _ hA hB t) (hc.intervalIntegrable 0 1)]
  simp [segment, F]

theorem hess_smooth (ha : ContDiff ℝ 3 a) : ContDiff ℝ 1 (hessian a) := by
  apply Newton.matrix_smooth
  intro i l
  exact (((ha.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).clm_apply contDiff_const).clm_apply contDiff_const

theorem coeff_smooth (j : ℕ) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (i l : ι) :
    ContDiff ℝ 1 (Function.uncurry (coeff j a b i l)) := by
  have h1 := (hess_smooth ha).comp (contDiff_fst (F := ℝ))
  have h2 := (hess_smooth hb).comp (contDiff_fst (F := ℝ))
  exact ((Newton.smooth j i l).of_le (by norm_num : 1 ≤ (2 : WithTop ℕ∞))).comp
    (h1.add (contDiff_snd.smul (h2.sub h1)))

theorem avg_smooth (j : ℕ) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (i l : ι) :
    ContDiff ℝ 1 (avg j a b i l) :=
  ContDiff.parametric_integral (n := 1) isCompact_Icc Subset.rfl
    isCompact_Icc.measure_lt_top.ne (coeff_smooth j ha hb i l)


theorem d_cont (f : X → ℝ → ℝ) (hf : ContDiff ℝ 1 f.uncurry) (x : X) :
    Continuous (fun t => fderiv ℝ (fun y => f y t) x) := by
  have e (t : ℝ) : fderiv ℝ (fun y => f y t) x =
      (fderiv ℝ f.uncurry (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    by
      have hd := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
      have h := (hf.differentiable one_ne_zero (x,t)).hasFDerivAt.comp x hd
      exact h.fderiv
  simp_rw [e]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem d_avg (f : X → ℝ → ℝ) (hf : ContDiff ℝ 1 f.uncurry) (x : X) (i : ι) :
    D i (fun y => ∫ t in Icc (0:ℝ) 1, f y t) x =
      ∫ t in Icc (0:ℝ) 1, D i (fun y => f y t) x := by
  have hd := hasFDerivAt_integral_of_contDiffOn (f := f) (μ := volume) (x₀ := x)
    univ_mem (isCompact_Icc (a := (0:ℝ)) (b := 1))
    isCompact_Icc.measure_lt_top.ne Subset.rfl hf.contDiffOn
  unfold D
  rw [hd.fderiv, ContinuousLinearMap.integral_apply (d_cont f hf x).integrableOn_Icc]

theorem avg_div (j : ℕ) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (x : X) (l : ι)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∑ i, D i (fun y => coeff j a b i l y t) x = 0) :
    ∑ i, D i (avg j a b i l) x = 0 := by
  have h (i : ι) : D i (avg j a b i l) x =
      ∫ t in Icc (0:ℝ) 1, D i (fun y => coeff j a b i l y t) x :=
    d_avg _ (coeff_smooth j ha hb i l) x i
  simp_rw [h]
  rw [← integral_finsetSum]
  · exact (setIntegral_congr_fun measurableSet_Icc (fun t ht => hd t ht)).trans (integral_zero _ _)
  · intro i _
    exact ((d_cont _ (coeff_smooth j ha hb i l) x).clm_apply continuous_const).integrableOn_Icc

theorem avg_symm (j : ℕ) (a b : X → ℝ) (x : X) (i l : ι) :
    avg j a b i l x = avg j a b l i x := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  exact congrArg (fun N : M => N l i) (MatrixPart.polar_symm
    (fun p => MatrixPart.newtonForm (segment (hessian a x) (hessian b x) t) p j))

theorem avg_pos (j : ℕ) (hm : Chain.MixedPositivity n (j+1))
    (x : X) (ha : Chain.Admissible (j+1) (hessian a x))
    (hb : Chain.Admissible (j+1) (hessian b x))
    (hp : Chain.Admissible (j+1) (hessian ψ x)) :
    0 ≤ lin (avg j a b) ψ x := by
  rw [avg_lin]
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  apply mixed j hm _ hp
  have hh := (ha.smul (sub_nonneg.mpr ht.2)).add (hb.smul ht.1) hm
  rw [sub_smul, one_smul] at hh
  rw [segment, smul_sub]
  convert hh using 1
  abel


theorem hess_segment (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (t : ℝ) (x : X) :
    hessian (a + t • (b - a)) x = segment (hessian a x) (hessian b x) t := by
  have hw : ContDiff ℝ 2 (b-a) := hb.sub ha
  have eq : fderiv ℝ (a + t • (b - a)) = fderiv ℝ a + t • fderiv ℝ (b-a) := by
    funext y
    rw [fderiv_add (ha.differentiable (by norm_num) y)
        ((hw.differentiable (by norm_num) y).const_smul t),
      fderiv_const_smul (hw.differentiable (by norm_num) y)]
    rfl
  have hua := (ha.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have huw := (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [segment, ← hess_diff ha hb]
  ext i l
  simp [hessian, eq, fderiv_add hua (huw.const_smul t), fderiv_const_smul huw]

theorem avg_column (j : ℕ) (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (x : X) (l : ι) :
    ∑ i, D i (avg j a b i l) x = 0 := by
  apply avg_div j ha hb x l
  intro t _
  have h : ContDiff ℝ 3 (a + t • (b-a)) := ha.add ((hb.sub ha).const_smul t)
  have hdiv := Newton.div_fin j h x l
  simp_rw [hess_segment (ha.of_le (by norm_num)) (hb.of_le (by norm_num)) t] at hdiv
  exact hdiv

theorem symm_hess (ha : ContDiff ℝ 2 a) (x : X) : (hessian a x)ᵀ = hessian a x := by
  have hs := (ha.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact Matrix.ext fun i l => hs (Pi.single l 1) (Pi.single i 1)

/-- The averaged Newton coefficient is a symmetric, divergence-free
linearization and pairs nonnegatively with any admissible test Hessian. -/
theorem linearization {k : ℕ} (hk : 1 ≤ k) (hm : Chain.MixedPositivity n k) :
    IntegrationLimit.Linearization n k := by
  cases k with
  | zero => omega
  | succ j =>
    intro K a b _ ha hb hA hB hz
    have ha' : ContDiff ℝ 2 a := ha.of_le (by norm_num)
    have hb' : ContDiff ℝ 2 b := hb.of_le (by norm_num)
    refine ⟨{
      A := avg j a b
      smooth := avg_smooth j ha hb
      left := ha'
      right := hb'
      eqOut := hz
      sign := fun x hx => ⟨hA x hx _ (by omega) le_rfl, hB x hx _ (by omega) le_rfl⟩
      symm := fun x _ => avg_symm j a b x
      div := fun x _ => avg_column j ha hb x
      linearize := fun x _ => avg_linearization j ha' hb' x (symm_hess ha' x) (symm_hess hb' x)
    }, ?_⟩
    intro ψ hp hψ x hx
    exact avg_pos (a := a) (b := b) (ψ := ψ) j hm x
      ⟨symm_hess ha' x,hA x hx⟩ ⟨symm_hess hb' x,hB x hx⟩ ⟨symm_hess hp x,hψ x hx⟩

end Hessian.SmoothIBP

