import Hessian.ConeIntegral
import Hessian.KernelIBP
import Hessian.KernelLimit

/-! Admissibility of the common convolution in Lemma 2.2. The smoothing
radii are fixed first. On the support of the translated kernel one may
pass to the local L¹ limit in the twice differentiated convolution. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Mollification
variable {n k : ℕ} {Ω : Set (Point n)} {μ : Measure Ω} {u : FieldOn Ω}

theorem kernel_identity {L P : Set (Point n)} (hl : IsCompact L) (hp : IsCompact P) (hLP : L ⊆ interior P)
    {g v : Point n → ℝ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g)
    (x : Point n) (hs : ∀ y, x-y ∈ tsupport g → y ∈ L)
    (hv : ∀ y ∈ P, ContDiffAt ℝ 2 v y) (i j : Fin n) :
    (∫ y in L, hessian g (x-y) i j * v y) = ∫ y in L, g (x-y) * hessian v y i j := by
  let w := P.indicator v
  have hi : Integrable w := (integrable_indicator_iff hp.measurableSet).mpr
    ((show ContinuousOn v P from fun y hy =>
      (hv y hy).continuousAt.continuousWithinAt).integrableOn_compact hp)
  have he : ∀ y ∈ L, w =ᶠ[𝓝 y] v := by
    intro y hy
    filter_upwards [mem_interior_iff_mem_nhds.mp (hLP hy)] with z hz
    exact indicator_of_mem hz _
  have hw : ∀ y, x-y ∈ tsupport g → ContDiffAt ℝ 2 w y := fun y hy =>
    (hv y (interior_subset (hLP (hs y hy)))).congr_of_eventuallyEq (he y (hs y hy))
  calc
    _ = ∫ y in L, hessian g (x-y) i j * w y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hl.measurableSet] with y hy
      rw [(he y hy).eq_of_nhds]
    _ = ∫ y, hessian g (x-y) i j * w y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [KernelIBP.hess_off (fun h => hy (hs y h)),zero_mul]
    _ = ∫ y, g (x-y) * hessian w y i j := by
      rw [← KernelIBP.hess_kernel hg hgc hi, KernelIBP.hess_input hg hgc hi x hw]
    _ = ∫ y in L, g (x-y) * hessian w y i j := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs y h)), zero_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hl.measurableSet] with y hy
      simp [hessian,(he y hy).fderiv.fderiv_eq]


theorem convolved {L E : Set Ω} (hk : k ≤ n) (hΩ : IsOpen Ω)
    (hu : HasHessian k u μ) (hL : IsCompact L) (hE : IsCompact E) (hLE : L ⊆ E)
    {g : Point n → ℝ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g)
    (h0 : ∀ y, 0 ≤ g y) (x : Point n)
    (hs : ∀ y, x-y ∈ tsupport g → y ∈ Subtype.val '' L) :
    closedCone k (hessian (g ⋆[lsmul ℝ ℝ,volume] Extension.real Subtype.val E u) x) := by
  obtain ⟨v,hv⟩ := hu.approx
  let _ := hΩ.locallyCompactSpace
  obtain ⟨P,hP,hLP,_⟩ := exists_compact_between hL isOpen_univ (subset_univ L)
  have hsub : Subtype.val '' L ⊆ interior (Subtype.val '' P) :=
    (image_mono hLP).trans (interior_maximal (image_mono interior_subset)
      (hΩ.isOpenMap_subtype_val _ isOpen_interior))
  let Z := fun m => Matrix.of fun i j => ∫ y in Subtype.val '' L,
    g (x-y) * hessian (v m) y i j
  have ha : ∀ᶠ m in atTop, Chain.Admissible k (Z m) := by
    filter_upwards [hv.2 L hL] with m hm
    refine ConeIntegral.weighted hk (hL.image continuous_subtype_val) (v := v m)
      (g := fun y => g (x-y)) ?_ (hg.continuous.comp (continuous_const.sub continuous_id))
      (fun y => h0 _)
    rintro y ⟨z,hz,rfl⟩
    exact hm z hz
  have hlim : Tendsto Z atTop
      (𝓝 (hessian (g ⋆[lsmul ℝ ℝ,volume] Extension.real Subtype.val E u) x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    rw [KernelIBP.hess_kernel hg hgc (extended_integrable hΩ hu hE) x i j]
    have hg' : Continuous (fun y => hessian g (x-y) i j) := by
      have hcont : Continuous (hessian g) := continuousOn_univ.mp (ConeIntegral.hess_cont
        (fun y _ => hg.contDiffAt.of_le (by norm_num)))
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (hcont.comp (continuous_const.sub continuous_id)))
    have hh := weighted_limit hΩ hu hv hL hE hLE hg'
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y hy
      rw [KernelIBP.hess_off (fun h => hy (hs y h)), zero_mul])] at hh
    apply hh.congr'
    filter_upwards [hv.2 P hP] with m hm
    apply kernel_identity (hL.image continuous_subtype_val) (hP.image continuous_subtype_val)
      hsub hg hgc x hs (v := v m) _ i j
    rintro y ⟨z,hz,rfl⟩
    exact (hm z hz).1
  exact (show Chain.Admissible k _ from (ConeIntegral.closed hk).mem_of_tendsto hlim ha).2

theorem cone_reg (hk : k ≤ n) (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) :
    ∀ {u μ}, HasHessian k u μ → ∀ K : Set Ω, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, closedCone k (hessian (reg E u i) x.val) := by
  intro u μ hu K hK
  obtain ⟨L,hL,_,he⟩ := patch hΩ E hK
  filter_upwards [he] with i hi
  intro x hx
  apply convolved hk hΩ hu hL (E.isCompact i) hi.1 (bump n i).contDiff_normed
    (bump n i).hasCompactSupport_normed (bump n i).nonneg_normed
  intro y hy
  apply hi.2 x hx
  rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right] at hy
  rwa [mem_closedBall,dist_comm,dist_eq_norm]

end Hessian.Mollification
