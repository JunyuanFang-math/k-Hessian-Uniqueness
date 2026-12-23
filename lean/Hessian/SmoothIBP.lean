import Hessian.Chain
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The compact perturbation in Lemma 2.2. For a symmetric linearization with
divergence-free columns the two integrations by parts combine into a single
divergence. Only the coefficient identities on the compact set are needed. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.SmoothIBP
variable {n k : ℕ}
local notation "X" => Point n
local notation "ι" => Fin n
local notation "Coeff" => Fin n → Fin n → Point n → ℝ
def D (i : ι) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (Pi.single i 1)
def lin (A : Coeff) (u : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, A i j x * hessian u x i j

/-- Regularity and the pointwise identities of the averaged Newton tensor. -/
structure Pair (k : ℕ) (K : Set (Point n)) (a b : Point n → ℝ) where
  A : Fin n → Fin n → Point n → ℝ
  smooth : ∀ i j, ContDiff ℝ 1 (A i j)
  left : ContDiff ℝ 2 a
  right : ContDiff ℝ 2 b
  eqOut : ∀ x ∉ K, b x = a x
  sign : ∀ x ∈ K, 0 ≤ F k a x ∧ 0 ≤ F k b x
  symm : ∀ x ∈ K, ∀ i j, A i j x = A j i x
  div : ∀ x ∈ K, ∀ j, ∑ i, D i (A i j) x = 0
  linearize : ∀ x ∈ K, F k b x - F k a x = lin A (b - a) x

variable {K : Set (Point n)} {u ψ a b : Point n → ℝ} {A : Fin n → Fin n → Point n → ℝ}

structure Pair.Test (P : Pair k K a b) (ψ : X → ℝ) : Prop where
  ordered : ∀ x ∈ K, a x ≤ b x
  smooth : ContDiff ℝ 2 ψ
  sign : ∀ x ∈ K, ψ x ≤ 0
  mixed : ∀ x ∈ K, 0 ≤ lin P.A ψ x

theorem smooth_D (h : ContDiff ℝ 2 u) (i : ι) : ContDiff ℝ 1 (D i u) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem D_D (h : ContDiff ℝ 2 u) (i j : ι) (x : X) :
    D i (D j u) x = hessian u x i j := by
  have h' := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  unfold D
  rw [fderiv_clm_apply h' (differentiableAt_const _)]
  simp [hessian]

theorem D_zero_out (hK : IsCompact K) (h : ∀ x ∉ K, u x = 0) (i : ι) :
    ∀ x ∉ K, D i u x = 0 := by
  intro x hx
  have h0 : u =ᶠ[𝓝 x] (fun _ => 0) :=
    by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h y hy
  simp [D, h0.fderiv_eq (𝕜 := ℝ)]

theorem D_zero (hK : IsCompact K) (h : ∀ x ∉ K, u x = 0) (hu : ContDiff ℝ 1 u) (i : ι) :
    (∫ x in K, D i u x) = 0 := by
  have hi {f : X → ℝ} (hf : Continuous f) (hz : ∀ x ∉ K, f x = 0) : Integrable f :=
    (integrableOn_iff_integrable_of_support_subset (μ := volume)
      (show Function.support f ⊆ K from fun x hx => Classical.byContradiction fun hn => hx (hz x hn))).mp
      (hf.continuousOn.integrableOn_compact hK)
  have hd := D_zero_out hK h i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hd]
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : X => (1 : ℝ)) (g := u) (v := Pi.single i 1)
    (by simp) (by simp only [one_mul]; exact hi ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const) hd)
    (by simp only [one_mul]; exact hi hu.continuous h)
    (fun _ _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
  simpa [D] using ht

def skew (u ψ : X → ℝ) (j : ι) (x : X) := ψ x * D j u x - u x * D j ψ x
def flux (A : Coeff) (u ψ : X → ℝ) (i : ι) (x : X) := ∑ j, A i j x * skew u ψ j x

theorem skew_smooth (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 ψ) (j : ι) :
    ContDiff ℝ 1 (skew u ψ j) :=
  ((hp.of_le (by norm_num : 1 ≤ (2 : WithTop ℕ∞))).mul (smooth_D hu j)).sub
    ((hu.of_le (by norm_num : 1 ≤ (2 : WithTop ℕ∞))).mul (smooth_D hp j))

theorem D_mul {f g : X → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : ι) (x : X) :
    D i (fun y => f y * g y) x = f x * D i g x + D i f x * g x := by
  unfold D
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp [mul_comm]

theorem D_skew (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 ψ) (i j : ι) (x : X) :
    D i (skew u ψ j) x = ψ x * hessian u x i j - u x * hessian ψ x i j +
      (D i ψ x * D j u x - D i u x * D j ψ x) := by
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hp' : ContDiff ℝ 1 ψ := hp.of_le (by norm_num)
  have h1 := (hp'.mul (smooth_D hu j)).differentiable one_ne_zero x
  have h2 := (hu'.mul (smooth_D hp j)).differentiable one_ne_zero x
  have e : D i (skew u ψ j) x = D i (fun y => ψ y * D j u y) x -
      D i (fun y => u y * D j ψ y) x := by
    unfold D skew
    rw [fderiv_fun_sub h1 h2]
    rfl
  rw [e, D_mul hp' (smooth_D hu j), D_mul hu' (smooth_D hp j), D_D hu, D_D hp]
  ring



theorem flux_integral (hK : IsCompact K) (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 ψ)
    (ha : ∀ i j, ContDiff ℝ 1 (A i j)) (hz : ∀ x ∉ K, u x = 0) :
    (∫ x in K, ∑ i, D i (flux A u ψ i) x) = 0 := by
  have h (i : ι) : ContDiff ℝ 1 (flux A u ψ i) :=
    ContDiff.sum (f := fun j x => A i j x * skew u ψ j x)
      fun j _ => (ha i j).mul (skew_smooth hu hp j)
  have h0 (i : ι) : ∀ x ∉ K, flux A u ψ i x = 0 := by
    intro x hx
    unfold flux
    exact Finset.sum_eq_zero fun j _ => by simp [skew, D_zero_out hK hz j x hx, hz x hx]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => D_zero hK (h0 i) (h i) i
  · intro i _
    exact (((h i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hK

set_option maxHeartbeats 600000 in
theorem flux_div (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 ψ)
    (ha : ∀ i j, ContDiff ℝ 1 (A i j)) (x : X)
    (hs : ∀ i j, A i j x = A j i x) (hd : ∀ j, ∑ i, D i (A i j) x = 0) :
    (∑ i, D i (flux A u ψ i) x) = ψ x * lin A u x - u x * lin A ψ x := by
  have e (i : ι) : D i (flux A u ψ i) x =
      ∑ j, (A i j x * D i (skew u ψ j) x + D i (A i j) x * skew u ψ j x) := by
    let f := fun j y => A i j y * skew u ψ j y
    calc
      _ = ∑ j, D i (f j) x := by
        unfold D flux
        rw [fderiv_fun_sum (A := f)
          (fun j _ => ((ha i j).mul (skew_smooth hu hp j)).differentiable one_ne_zero x)]
        simp only [sum_apply]
      _ = _ := Finset.sum_congr rfl fun j _ => D_mul (ha i j) (skew_smooth hu hp j) i x
  have cancel : (∑ i, ∑ j, D i (A i j) x * skew u ψ j x) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hd, zero_mul, Finset.sum_const_zero]
  have skew_zero : (∑ i, ∑ j, A i j x * (D i ψ x * D j u x - D i u x * D j ψ x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [hs i j, mul_comm (D i ψ x)]
  simp_rw [e]
  simp only [Finset.sum_add_distrib]
  rw [cancel, add_zero]
  simp_rw [D_skew hu hp]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [skew_zero, add_zero]
  simp only [lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lin_cont (ha : ∀ i j, ContDiff ℝ 1 (A i j)) (hu : ContDiff ℝ 2 u) :
    Continuous (lin A u) := by
  unfold lin
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply (ha i j).continuous.mul
  simp_rw [← D_D hu]
  exact ((smooth_D hu j).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Integration by parts twice for a compact perturbation. -/
theorem green (hK : IsCompact K) (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 2 ψ)
    (ha : ∀ i j, ContDiff ℝ 1 (A i j)) (hz : ∀ x ∉ K, u x = 0)
    (hs : ∀ x ∈ K, ∀ i j, A i j x = A j i x)
    (hd : ∀ x ∈ K, ∀ j, ∑ i, D i (A i j) x = 0) :
    (∫ x in K, ψ x * lin A u x) = ∫ x in K, u x * lin A ψ x := by
  apply sub_eq_zero.mp
  rw [← integral_sub (f := fun x => ψ x * lin A u x) (g := fun x => u x * lin A ψ x)
      ((hp.continuous.mul (lin_cont ha hu)).continuousOn.integrableOn_compact hK)
      ((hu.continuous.mul (lin_cont ha hp)).continuousOn.integrableOn_compact hK)]
  refine Eq.trans ?_ (flux_integral hK hu hp ha hz)
  exact setIntegral_congr_fun hK.measurableSet fun x hx =>
    (flux_div hu hp ha x (hs x hx) (hd x hx)).symm


theorem continuous_F (k : ℕ) (hu : ContDiff ℝ 2 u) : Continuous (F k u) := by
  unfold F sigma
  apply continuous_finsetSum
  intro s _
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.submatrix_apply, ← D_D hu]
  exact ((smooth_D hu _).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The linearized identity for two smooth Hessian densities. -/
theorem Pair.greenF (P : Pair k K a b) (hK : IsCompact K) (hp : ContDiff ℝ 2 ψ) :
    (∫ x in K, ψ x * F k b x) - (∫ x in K, ψ x * F k a x) =
      ∫ x in K, (b x - a x) * lin P.A ψ x := by
  rw [← integral_sub (f := fun x => ψ x * F k b x) (g := fun x => ψ x * F k a x)
    ((hp.continuous.mul (continuous_F k P.right)).continuousOn.integrableOn_compact hK)
    ((hp.continuous.mul (continuous_F k P.left)).continuousOn.integrableOn_compact hK)]
  have hs : ∀ x ∉ K, (b - a) x = 0 := fun x hx => sub_eq_zero.mpr (P.eqOut _ hx)
  refine Eq.trans ?_ (green hK (P.right.sub P.left) hp P.smooth hs P.symm P.div)
  exact setIntegral_congr_fun hK.measurableSet fun x hx => by rw [← mul_sub, P.linearize x hx]; rfl

theorem Pair.real_mass (P : Pair k K a b) (hK : IsCompact K) :
    (∫ x in K, F k a x) = ∫ x in K, F k b x := by
  have h := P.greenF (ψ := fun _ => 1) hK contDiff_const
  have hzero (x : X) : lin P.A (fun _ => 1) x = 0 := by
    simp [lin, hessian]
  simp only [one_mul, hzero, mul_zero, integral_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem Pair.real_weighted (P : Pair k K a b) (hK : IsCompact K) (T : P.Test ψ) :
    (∫ x in K, -ψ x * F k b x) ≤ ∫ x in K, -ψ x * F k a x := by
  have h := P.greenF hK T.smooth
  have hp : 0 ≤ (∫ x in K, (b x - a x) * lin P.A ψ x) := by
    exact setIntegral_nonneg hK.measurableSet fun x hx =>
      mul_nonneg (sub_nonneg.mpr (T.ordered x hx)) (T.mixed x hx)
  simp only [neg_mul, integral_neg, neg_le_neg_iff]
  exact sub_nonneg.mp (h.symm ▸ hp)

variable {Ω : Set (Point n)} {L : Set Ω}

/-- The ambient Lebesgue integral of a density agrees with the integral
on a compact patch of the subtype representing the open domain. -/
theorem volume_patch (hΩ : IsOpen Ω) (hL : IsCompact L) (f : X → ℝ≥0∞) :
    (∫⁻ x in Subtype.val '' L, f x) = ∫⁻ x in L, f x.val ∂dx Ω := by
  have emb := MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hs : Subtype.val '' L ⊆ Set.range (Subtype.val : Ω → X) := image_subset_range _ _
  rw [← emb.lintegral_map (μ := (dx Ω).restrict L) f]
  have e : (dx Ω).restrict L =
      (dx Ω).restrict ((Subtype.val : Ω → X) ⁻¹' (Subtype.val '' L)) := by
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  rw [e, ← Measure.restrict_map emb.measurable (emb.measurableSet_image' hL.measurableSet),
    dx, emb.map_comap, Measure.restrict_restrict_of_subset hs]

theorem smooth_patch (hΩ : IsOpen Ω) (hL : IsCompact L) (hu : ContDiff ℝ 2 u)
    (hfu : ∀ x ∈ Subtype.val '' L, 0 ≤ F k u x)
    {f : X → ℝ} (hf : Continuous f) (hs : ∀ x ∈ Subtype.val '' L, 0 ≤ f x) :
    (∫⁻ x in L, ENNReal.ofReal (f x.val) ∂smoothMeasure k Ω u) =
      ENNReal.ofReal (∫ x in Subtype.val '' L, f x * F k u x) := by
  have hK := hL.image continuous_subtype_val
  have hc := continuous_F k hu
  have hi : IntegrableOn (fun x => f x * F k u x) (Subtype.val '' L) :=
    (hf.mul hc).continuousOn.integrableOn_compact hK
  have hn : 0 ≤ᵐ[volume.restrict (Subtype.val '' L)] (fun x => f x * F k u x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact mul_nonneg (hs x hx) (hfu x hx)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, volume_patch hΩ hL,
    smoothMeasure, setLIntegral_withDensity_eq_setLIntegral_mul (dx Ω)
      (f := fun x => ENNReal.ofReal (F k u x.val)) (g := fun x => ENNReal.ofReal (f x.val))
      (hc.comp continuous_subtype_val).measurable.ennreal_ofReal
      (hf.comp continuous_subtype_val).measurable.ennreal_ofReal hL.measurableSet]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (hs _ ⟨x,hx,rfl⟩), mul_comm]

theorem Pair.mass (P : Pair k (Subtype.val '' L) a b) (hΩ : IsOpen Ω) (hL : IsCompact L) :
    (smoothMeasure k Ω a) L = (smoothMeasure k Ω b) L := by
  have ha := smooth_patch hΩ hL P.left (fun x hx => (P.sign x hx).1)
    (f := fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  have hb := smooth_patch hΩ hL P.right (fun x hx => (P.sign x hx).2)
    (f := fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  simpa using (ha.trans ((congrArg ENNReal.ofReal (by
    simpa using P.real_mass (hL.image continuous_subtype_val))).trans hb.symm))

theorem Pair.weighted (P : Pair k (Subtype.val '' L) a b) (hΩ : IsOpen Ω)
    (hL : IsCompact L) (htest : P.Test ψ) :
    (∫⁻ x in L, ENNReal.ofReal (-ψ x.val) ∂smoothMeasure k Ω b) ≤
      ∫⁻ x in L, ENNReal.ofReal (-ψ x.val) ∂smoothMeasure k Ω a := by
  have hs (x) (hx : x ∈ Subtype.val '' L) : 0 ≤ -ψ x := neg_nonneg.mpr (htest.sign x hx)
  rw [smooth_patch hΩ hL P.right (fun x hx => (P.sign x hx).2) (f := fun x => -ψ x) htest.smooth.continuous.neg hs,
    smooth_patch hΩ hL P.left (fun x hx => (P.sign x hx).1) (f := fun x => -ψ x) htest.smooth.continuous.neg hs]
  exact ENNReal.ofReal_le_ofReal (P.real_weighted (hL.image continuous_subtype_val) htest)

end Hessian.SmoothIBP

