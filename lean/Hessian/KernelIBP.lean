import Hessian.Model
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Pointwise convolution identities for smooth compactly supported kernels.
The two integrations by parts only require smoothness of the input on a
neighborhood of the translated support. -/

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Hessian.KernelIBP
variable {n : ℕ} {f g : Point n → ℝ}
local notation "X" => Point n
local notation "ι" => Fin n

def d (i : ι) (g : X → ℝ) (x : X) := fderiv ℝ g x (Pi.single i 1)

theorem d_d {x : X} (h : ContDiffAt ℝ 2 g x) (i j : ι) :
    d i (d j g) x = hessian g x i j := by
  have h' := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold d
  rw [fderiv_clm_apply h' (differentiableAt_const _)]
  simp [hessian]

theorem d_sub (hg : ContDiff ℝ 1 g) (x y : X) (i : ι) :
    d i (fun z => g (x-z)) y = - d i g (x-y) := by
  have h := ((hg.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x))
  change fderiv ℝ (g ∘ HSub.hSub x) y _ = _
  rw [h.fderiv]
  simp [d]

theorem d_supp (g : X → ℝ) (i : ι) : tsupport (d i g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  apply Function.support_subset_iff'.mpr
  intro x hx
  have h : x ∉ tsupport (fderiv ℝ g) := fun hy => hx (tsupport_fderiv_subset ℝ hy)
  simp [d, image_eq_zero_of_notMem_tsupport h]

theorem d_compact (hc : HasCompactSupport g) (i : ι) : HasCompactSupport (d i g) :=
  hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (d_supp g i)

theorem ibp (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (h : ∀ y ∈ tsupport g, ContDiffAt ℝ 1 f y) (i : ι) :
    (∫ y, g y * d i f y) = -(∫ y, d i g y * f y) := by
  have hi {w : X → ℝ} (hw : ContinuousOn w (tsupport g))
      (hz : ∀ y ∉ tsupport g, w y = 0) : Integrable w :=
    (integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.mpr hz)).mp (hw.integrableOn_compact hc.isCompact)
  have C : ContinuousOn f (tsupport g) :=
    fun y hy => (h y hy).continuousAt.continuousWithinAt
  have C' : ContinuousOn (d i f) (tsupport g) := fun y hy =>
    (((h y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have G : Continuous (d i g) := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · apply hi (G.continuousOn.mul C)
    exact fun y hy => mul_eq_zero_of_left
      (image_eq_zero_of_notMem_tsupport (fun hz => hy (d_supp g i hz))) _
  · apply hi (hg.continuous.continuousOn.mul C')
    exact fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  · apply hi (hg.continuous.continuousOn.mul C)
    exact fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  · exact fun y _ => hg.differentiable one_ne_zero y
  · exact fun y hy => (h y hy).differentiableAt one_ne_zero

theorem shift (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : X) (h : ∀ y, x-y ∈ tsupport g → ContDiffAt ℝ 1 f y) (i : ι) :
    (∫ y, d i g (x-y) * f y) = ∫ y, g (x-y) * d i f y := by
  have hφ : ContDiff ℝ 1 (fun z => g (x-z)) :=
    hg.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport (fun z => g (x-z)) = {z | x-z ∈ tsupport g} :=
    tsupport_comp_eq_preimage g (Homeomorph.subLeft x)
  have ht : ∀ y ∈ tsupport (fun z => g (x-z)), ContDiffAt ℝ 1 f y := by rw [hs]; exact h
  have he := ibp hφ (hc.comp_homeomorph (Homeomorph.subLeft x)) ht i
  simp only [d_sub hg, neg_mul, integral_neg, neg_neg] at he
  exact he.symm

theorem derivative (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hf : Integrable f) (i : ι) :
    d i (g ⋆[lsmul ℝ ℝ, volume] f) = d i g ⋆[lsmul ℝ ℝ, volume] f := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  funext x
  change fderiv ℝ (g ⋆[L,volume] f) x (Pi.single i 1) = (d i g ⋆[L, volume] f) x
  rw [← convolution_flip L, ← convolution_flip (f := d i g) L,
    (hc.hasFDerivAt_convolution_right L.flip hf.locallyIntegrable hg x).fderiv,
    convolution_precompR_apply L.flip hf.locallyIntegrable (hc.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero)]
  rfl

theorem hess_kernel (hg : ContDiff ℝ 3 g) (hc : HasCompactSupport g)
    (hf : Integrable f) (x : X) (i j : ι) :
    hessian (g ⋆[lsmul ℝ ℝ, volume] f) x i j = ∫ y, hessian g (x-y) i j * f y := by
  have hs := hc.contDiff_convolution_left (lsmul ℝ ℝ) hg hf.locallyIntegrable
  have h2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (d j g) := (h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [← d_d ((hs.of_le (by norm_num : 2 ≤ (3 : WithTop ℕ∞))).contDiffAt (x := x)),
    derivative (hg.of_le (by norm_num)) hc hf, derivative hd (d_compact hc j) hf, convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul, d_d (h2.contDiffAt)]


theorem hess_off {z : X} (hz : z ∉ tsupport g) (i j : ι) :
    hessian g z i j = 0 := by
  have he : z ∉ tsupport (fderiv ℝ (fderiv ℝ g)) :=
    fun h => hz (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  simp [hessian, image_eq_zero_of_notMem_tsupport he]

theorem input_integrable (hg : Continuous g) (hc : HasCompactSupport g)
    (x : X) (h : ∀ y, x-y ∈ tsupport g → ContDiffAt ℝ 2 f y) (i j : ι) :
    Integrable (fun y => g (x-y) * hessian f y i j) := by
  let K := {y | x-y ∈ tsupport g}
  have hk : IsCompact K := by
    have hs : tsupport (fun z => g (x-z)) = K := tsupport_comp_eq_preimage g (Homeomorph.subLeft x)
    rw [← hs]
    exact (hc.comp_homeomorph (Homeomorph.subLeft x)).isCompact
  have hs : Function.support (fun y => g (x-y) * hessian f y i j) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro y hy
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply ContinuousOn.integrableOn_compact hk
  intro y hy
  have hc' := ((h y hy).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  exact ((hg.comp (continuous_const.sub continuous_id)).continuousAt.mul
    ((hc'.clm_apply continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt

theorem hess_input (hg : ContDiff ℝ 3 g) (hc : HasCompactSupport g) (hf : Integrable f)
    (x : X) (h : ∀ y, x-y ∈ tsupport g → ContDiffAt ℝ 2 f y) (i j : ι) :
    hessian (g ⋆[lsmul ℝ ℝ, volume] f) x i j = ∫ y, g (x-y) * hessian f y i j := by
  have g1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have g2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have gd : ContDiff ℝ 1 (d i g) := (g2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have f1 : ∀ y, x-y ∈ tsupport (d i g) → ContDiffAt ℝ 1 f y :=
    fun y hy => (h y (d_supp g i hy)).of_le (by norm_num)
  have f2 : ∀ y, x-y ∈ tsupport g → ContDiffAt ℝ 1 (d j f) y :=
    fun y hy => ((h y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have e (y : X) : hessian g (x-y) i j = d j (d i g) (x-y) := by
    rw [d_d g2.contDiffAt]
    exact (g2.contDiffAt (x := x-y)).isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)
  rw [hess_kernel hg hc hf x i j]
  simp_rw [e]
  rw [shift gd (d_compact hc i) x f1 j, shift g1 hc x f2 i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : x-y ∈ tsupport g
  · simp only [d_d (h y hy)]
  · simp [image_eq_zero_of_notMem_tsupport hy]

end Hessian.KernelIBP

