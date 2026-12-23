import Hessian.RegEntire
import Hessian.Liouville

/-! Smooth admissible approximations for the Liouville argument.  The
whole-space function may take both signs. Only a local upper bound is used
to identify the Hessian of its convolution with that of a local gap. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal Convolution ContDiff
noncomputable section
namespace Hessian.Reg
open Mollification Approx TW2Bridge ClassicalBounds Conditional
section Product
variable {n k : ℕ}
local notation "Z" => Point n
variable {u : FieldOn (univ : Set (Point n))} {f : Point n → ℝ}

/-- No bound on the function at infinity is required. -/
private theorem ball_conv_cone (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u ⟨x,mem_univ _⟩ = (f x : EReal))
    (i : ℕ) (x : Z) : closedCone k (hessian (conv i f) x) := by
  let ψ := (bump n i).normed volume
  let U := ball x ((bump n i).rOut + 1)
  have ho : IsOpen U := isOpen_ball
  have hl : IsCompact (closure U) :=
    (isCompact_closedBall x _).closure_of_subset ball_subset_closedBall
  obtain ⟨K,hK,hUK,hKu⟩ := exists_compact_between hl isOpen_univ (subset_univ _)
  obtain ⟨C,hC⟩ := compact_upper hu hK hKu
  have hU := subset_univ U
  have hsupport (z : Z) (hz : z ∈ ball x 1) (y : Z) (hy : ψ (z-y) ≠ 0) : y ∈ U := by
    have h : z - y ∈ Function.support ((bump n i).normed volume) := hy
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h
    exact mem_ball.mpr ((dist_triangle y z x).trans_lt (add_lt_add h (mem_ball.mp hz)))
  obtain ⟨hfin,hint⟩ := local_integrability hk isOpen_univ hu
  let g := fun y => (gap u C hU y).toReal
  have hg : Integrable g :=
    (gap_integrable isOpen_univ hu hfin hint ho hl (subset_univ _) hU C).1
  have he : conv i f =ᶠ[𝓝 x] fun z => C - conv i g z := by
    filter_upwards [ball_mem_nhds x zero_lt_one] with z hz
    have hprod : Integrable (fun y => ψ y * g (z-y)) := existsAt hg i z
    have hψ : Integrable (fun y => ψ y * C) := (bump n i).integrable_normed.mul_const C
    calc
      _ = ∫ y, ψ y * C - ψ y * g (z-y) := by
        rw [conv, convolution_def]
        apply integral_congr_ae
        filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae hf]
          with y hy
        change ψ y * f (z-y) = ψ y * C - ψ y * g (z-y)
        by_cases h : ψ y = 0
        · simp [h]
        let w : (univ : Set Z) := ⟨z-y, mem_univ _⟩
        have hw : u w = ↑(f (z-y)) := hy
        have hwu := hsupport z hz (z-y) (by rwa [sub_sub_cancel])
        have hle := hC w (interior_subset (hUK (subset_closure hwu)))
        rw [hw,EReal.coe_le_coe_iff] at hle
        have hbot : u w ≠ ⊥ := by rw [hw]; exact EReal.coe_ne_bot _
        change ψ y * f (z-y) = ψ y * C - ψ y * (gap u C hU w.val).toReal
        rw [real_gap hu hU w hwu hbot, hw, EReal.toReal_coe,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
        ring
      _ = _ := by
        rw [integral_sub hψ hprod, integral_mul_const, show (∫ y, ψ y) = 1 from
          (bump n i).integral_normed, one_mul]
        rfl
  rw [hessian_const_sub he]
  exact gap_cone hk hkn isOpen_univ hu hfin hint U hU ho hl (subset_univ _)
    hK hUK hKu hC ψ (bump n i).contDiff_normed (bump n i).hasCompactSupport_normed
    (bump n i).nonneg_normed x (hsupport x (mem_ball_self zero_lt_one))

/-- The convolution is unchanged on a fixed bounded set after cutting off
the input on a slightly larger ball. -/
private theorem ball_conv_l1 (hf : LocallyIntegrable f volume)
    {K : Set Z} (hK : MeasurableSet K) (hB : Bornology.IsBounded K) :
    Tendsto (fun i => ∫ x in K, |conv i f x - f x|) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : Z)).mp hB
  let U := closedBall (0 : Z) (1 + R)
  let g := U.indicator f
  have hg : Integrable g :=
    (hf.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have ht : Tendsto (fun i => ∫ x, |conv i g x - g x|) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (conv_L1 hg)
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun i => ?_
    dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => |conv i g x - g x|)
      ((conv_integrable hg i).sub hg).abs
      (Eventually.of_forall fun _ => abs_nonneg _), ENNReal.toReal_ofReal
      (integral_nonneg fun _ => abs_nonneg _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [(shrink (n := n)).eventually_lt_const zero_lt_one] with i hi
  refine le_trans ?_ (setIntegral_le_integral (s := K) (f := fun x => |conv i g x - g x|)
    ((conv_integrable hg i).sub hg).abs
    (Eventually.of_forall fun _ => abs_nonneg _))
  apply le_of_eq
  apply setIntegral_congr_fun hK
  intro x hx
  have hsub : ball x 1 ⊆ U := fun y hy => mem_closedBall.mpr
    ((dist_triangle y x 0).trans (add_le_add (mem_ball.mp hy).le (mem_ball.mp (hR hx)).le))
  have he : EqOn f g (ball x 1) := fun y hy => (indicator_of_mem (hsub hy) f).symm
  dsimp only
  rw [conv_eq i x (he.mono (ball_subset_ball hi.le)), he (mem_ball_self zero_lt_one)]

end Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

set_option maxHeartbeats 800000 in
/-- Smooth admissible approximation on every ball for any entire
admissible field, with no sign or growth hypothesis. -/
theorem ball_mollify (hk : 1 ≤ k) (hkn : k ≤ N) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal)) :
    (∀ R : ℝ, 0 < R → IntegrableOn f (ball 0 R) volume) ∧
    ∃ m, Liouville.Euclidean.Approximates k f m := by
  let e := (coord N).symm.trans (changeBasis ι).toContinuousLinearEquiv
  have ep : MeasurePreserving e volume volume :=
    (changeBasis ι).measurePreserving.comp (coord_symm_volume N)
  have em := e.toHomeomorph.measurableEmbedding
  let U : FieldOn D := b ∘ spaceChart ι
  let g := f ∘ e
  have hU : Phi k U := hb
  have hg : ∀ᵐ x ∂volume, U ⟨x,mem_univ _⟩ = (g x : EReal) :=
    ep.quasiMeasurePreserving.ae he
  have hi : LocallyIntegrable f volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have hl := (Approx.local_integrability hk isOpen_univ hU).2 _
      ((spaceChart ι).isCompact_preimage.mpr hK)
    have eq : ∀ᵐ x ∂dx D, (U x).toReal = (f ∘ spaceChart ι) x := by
      filter_upwards [(space_volume ι).quasiMeasurePreserving.ae he] with x hx
      simp only [U,Function.comp_apply,hx,EReal.toReal_coe]
    have hi' := ((space_volume ι).integrableOn_image (spaceChart ι).measurableEmbedding
      (f := f)).mpr (hl.congr (ae_restrict_of_ae eq))
    rwa [image_preimage_eq _ (spaceChart ι).surjective] at hi'
  have gi : LocallyIntegrable g volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact (ep.integrableOn_image em).mp (hi.integrableOn_isCompact (hK.image e.continuous))
  let v := fun i => conv i g ∘ e.symm
  refine ⟨fun R _ => (hi.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
    ball_subset_closedBall, v, ?_, ?_⟩
  · intro i
    have hs : ContDiff ℝ ∞ (conv i g) :=
      (bump N i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (bump N i).contDiff_normed gi
    refine ⟨hs.comp e.symm.contDiff, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := (changeBasis ι).surjective y
    change Chain.Admissible k (pull (ClassicalBounds.H (v i) (changeBasis ι x)))
    have hcomp : v i ∘ changeBasis ι = conv i g ∘ coord N := by
      funext z
      exact congrArg (conv i g) (by
        change coord N ((changeBasis ι).symm (changeBasis ι z)) = coord N z
        rw [LinearIsometryEquiv.symm_apply_apply])
    rw [← changeBasis_H, hcomp, hess_comp]
    exact ⟨SmoothIBP.symm_hess (hs.of_le (by simp)) _, ball_conv_cone hk hkn hU hg _ _⟩
  · intro R _
    have hK := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : Y) R)
    have hB : Bornology.IsBounded (e ⁻¹' ball (0:Y) R) :=
      hK.isBounded.subset (preimage_mono ball_subset_closedBall)
    refine (ball_conv_l1 gi (measurableSet_ball.preimage em.measurable) hB).congr fun i => ?_
    have eq := (ep.restrict_preimage (measurableSet_ball (x := (0:Y)) (ε := R))).integral_comp
      em (fun y => |v i y - f y|)
    simp only [v, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at eq
    exact eq

end Hessian.Reg
