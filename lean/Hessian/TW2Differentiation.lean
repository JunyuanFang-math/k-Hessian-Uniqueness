import Hessian.TW2Mollification
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The distributional Hessian of a mollification, with localization -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Distributions ContDiff Convolution
namespace TW2

variable {n : ℕ} {Ω : Domain n}

private lemma first_conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x w : E) :
    fderiv ℝ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) μ) x w =
      convolution f (fun y => fderiv ℝ g y w) (ContinuousLinearMap.mul ℝ ℝ) μ x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := (hc.hasFDerivAt_convolution_right L hf hg x).fderiv
  have hi := (hc.fderiv ℝ).convolutionExists_right (L.precompR E) hf
    (hg.continuous_fderiv one_ne_zero) x
  change fderiv ℝ (convolution f g L μ) x w = _
  rw [hd]
  exact ContinuousLinearMap.integral_apply hi w

private lemma second_conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    {f g : E → ℝ} (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x v w : E) :
    fderiv ℝ (fderiv ℝ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) μ)) x v w =
      ∫ y, f y * fderiv ℝ (fderiv ℝ g) (x-y) v w ∂μ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let D := fun (φ : E → ℝ) (y : E) => fderiv ℝ φ y w
  have deriv (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : E) :
      fderiv ℝ (D φ) z v = fderiv ℝ (fderiv ℝ φ) z v w := by
    have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    have h := ((hd.differentiable one_ne_zero z).hasFDerivAt.clm_apply
      (hasFDerivAt_const w z)).fderiv
    unfold D
    rw [h]
    simp
  have hdg : ContDiff ℝ 1 (D g) :=
    (hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hcg : HasCompactSupport (D g) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ).isCompact
    intro y hy
    apply subset_tsupport
    intro he
    apply hy
    simp [D, he]
  have he : D (convolution f g L μ) = convolution f (D g) L μ :=
    funext fun z => first_conv hf (hg.of_le (by simp)) hc z w
  rw [← deriv _ (hc.contDiff_convolution_right L (n := ⊤) hf hg), he, first_conv hf hdg hcg]
  exact integral_congr_ae (Eventually.of_forall fun y => congrArg (fun t => f y * t) (deriv g hg (x-y)))

private lemma reflected {φ : 𝓓(Ω, ℝ)} {x : Space n} {g : Space n → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : ∀ y, φ y = g (x-y)) (i j : Fin n) (y : Space n) :
    (TestFunction.lineDerivCLM ℝ (basisVec j)
      (TestFunction.lineDerivCLM ℝ (basisVec i) φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) y =
      hess g (x-y) i j := by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (basisVec i) φ
  have hψ : ⇑ψ = fun z => - (fderiv ℝ g (x-z) (basisVec i)) := by
    funext z
    rw [show ψ = _ from rfl, TestFunction.lineDerivCLM_apply_of_le (by simp)]
    rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
    have hd := ((hg.differentiable (by simp) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)).fderiv
    rw [show ⇑φ = g ∘ (HSub.hSub x) from funext he, hd]
    simp
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  change lineDeriv ℝ ψ y (basisVec j) = _
  rw [(ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hψ]
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hd' := ((hd.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
  have he' := (hd'.clm_apply (hasFDerivAt_const (basisVec i) y)).neg.fderiv
  change fderiv ℝ (-(fun z => ((fderiv ℝ g) ∘ (HSub.hSub x)) z (basisVec i))) y
    (basisVec j) = _
  rw [he']
  have hsym := hg.contDiffAt.isSymmSndFDerivAt (x := x-y) (by simp)
  simpa [hess] using hsym (basisVec j) (basisVec i)

theorem differentiate_kernel {V : Set (Space n)} {δ r : ℝ} {u : Space n → EReal}
    {T : 𝓓'(Ω, ℝ)} (p : Kernel n) (hm : Margin Ω V δ) (rep : Represents T u)
    (hr : r ∈ Ioo 0 δ) {x} (hx : x ∈ V) : ∃ φ : 𝓓(Ω, ℝ),
    (∀ y, φ y = p.scaled r (x-y)) ∧ hess (moll p u r) x = distHess T φ := by
  let K := closedBall x δ
  let f := fun y => (u y).toReal
  let g := p.scaled r
  have hk := isCompact_closedBall x δ
  have hf : LocallyIntegrable (K.indicator f) volume :=
    ((rep.2.1.integrableOn_compact_subset (hm.2 x hx) hk).integrable_indicator
      hk.measurableSet).locallyIntegrable
  have hsub : Function.support (fun y => g (x-y)) ⊆ K := by
    intro y hy
    by_contra h
    rw [show K = closedBall x δ from rfl, mem_closedBall, dist_comm, dist_eq_norm, not_le] at h
    exact hy (p.away hr.1 (hr.2.trans h).le)
  let φ : 𝓓(Ω, ℝ) := ⟨fun y => g (x-y),
    (p.scaled_smooth r).comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.of_support_subset_isCompact hk hsub,
    (closure_minimal hsub hk.isClosed).trans (hm.2 x hx)⟩
  have he : moll p u r =ᶠ[𝓝 x] convolution (K.indicator f) g
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    filter_upwards [ball_mem_nhds x (sub_pos.mpr hr.2)] with z hz
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only [g,f]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
    · have hd : r ≤ ‖z-y‖ := by
        rw [← dist_eq_norm, dist_comm]
        have := mem_ball.mp hz
        change y ∉ closedBall x δ at hy
        rw [mem_closedBall, not_le] at hy
        linarith [dist_triangle y z x]
      rw [p.away hr.1 hd, map_zero, map_zero]
  refine ⟨φ,fun _ => rfl,?_⟩
  have hloc : hess (moll p u r) x =
      hess (convolution (K.indicator f) g (ContinuousLinearMap.mul ℝ ℝ) volume) x := by
    unfold hess
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  rw [hloc]
  ext i j
  have hcv : hess (convolution (K.indicator f) g (ContinuousLinearMap.mul ℝ ℝ) volume) x i j =
      ∫ y, K.indicator f y * hess g (x-y) i j :=
    second_conv hf (p.scaled_smooth r) (p.compact hr.1) x (basisVec i) (basisVec j)
  rw [hcv]
  unfold distHess
  rw [Matrix.of_apply, ← rep.2.2, Distribution.ofFun_apply rep.2.1]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy, reflected (φ := φ) (x := x) (p.scaled_smooth r)
      (fun _ => rfl), smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem hy, zero_mul]
    have heq : hess g (x-y) i j = 0 := by
      change y ∉ closedBall x δ at hy
      rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
      have hz : g =ᶠ[𝓝 (x-y)] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hr.2.trans hy))] with z hz
        exact p.away hr.1 hz.le
      unfold hess
      rw [(hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
      simp
    rw [reflected (φ := φ) (x := x) (p.scaled_smooth r) (fun _ => rfl), heq, zero_smul]

end TW2
