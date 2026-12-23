import Hessian.ConvolvedCone
import Hessian.WindowTest

/-! The trace of the Hessian commutes with convolution against a smooth
compactly supported kernel on an interior patch. This includes the mass of
the limiting measure on poles. -/
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.LinearMax
open Mollification
variable {n : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {μ : Measure Ω}
    {L E : Set Ω} {g : Point n → ℝ}

/-- The graph and integration by parts identify the ordinary Laplacian
of the convolution with the convolution of the Hessian measure. -/
theorem kernel (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ)
    (hL : IsCompact L) (hE : IsCompact E) (hLE : L ⊆ E)
    (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) (x : Point n)
    (hs : ∀ y, x-y ∈ tsupport g → y ∈ Subtype.val '' L) :
    F 1 (g ⋆[lsmul ℝ ℝ,volume] Extension.real Subtype.val E u) x =
      ∫ y, g (x-y.val) ∂μ := by
  let _ := hΩ.locallyCompactSpace
  obtain ⟨v,hv⟩ := hu.approx
  obtain ⟨P,hP,hLP,_⟩ := exists_compact_between hL isOpen_univ (subset_univ L)
  have hsub : Subtype.val '' L ⊆ interior (Subtype.val '' P) :=
    (image_mono hLP).trans (interior_maximal (image_mono interior_subset)
      (hΩ.isOpenMap_subtype_val _ isOpen_interior))
  have hzero (y : Ω) (hy : y ∉ L) : g (x-y.val) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hy (Subtype.val_injective.mem_set_image.mp (hs _ h))
  have hc : Continuous (fun y : Point n => g (x-y)) := hg.continuous.comp
    (continuous_const.sub continuous_id)
  have ht := Reg.window_test le_rfl hΩ hu hv (hc.comp continuous_subtype_val)
    (HasCompactSupport.of_support_subset_isCompact hL
      (fun y hy => by_contra fun h => hy (hzero y h)))
  refine tendsto_nhds_unique ?_ ht
  let A := Subtype.val '' L
  let Z (i : Fin n) (m : ℕ) := ∫ y in A, g (x-y) * hessian (v m) y i i
  have hA := hL.image continuous_subtype_val
  have hlim (i : Fin n) : Tendsto (Z i) atTop
      (𝓝 (hessian (g ⋆[lsmul ℝ ℝ,volume] Extension.real Subtype.val E u) x i i)) := by
    rw [KernelIBP.hess_kernel hg hgc (extended_integrable hΩ hu hE) x i i]
    have hg' : Continuous (fun y => hessian g (x-y) i i) := by
      have hcont : Continuous (hessian g) := continuousOn_univ.mp (ConeIntegral.hess_cont
        (fun y _ => hg.contDiffAt.of_le (by norm_num)))
      exact (continuous_apply i).comp ((continuous_apply i).comp
        (hcont.comp (continuous_const.sub continuous_id)))
    have hh := weighted_limit hΩ hu hv hL hE hLE hg'
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y hy
      rw [KernelIBP.hess_off (fun h => hy (hs y h)),zero_mul])] at hh
    apply hh.congr'
    filter_upwards [hv.2 P hP] with m hm
    apply kernel_identity hA (hP.image continuous_subtype_val) hsub hg hgc x hs (v := v m) _ i i
    rintro y ⟨z,hz,rfl⟩
    exact (hm z hz).1
  have hemb := MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hp := (measurePreserving_subtype_coe (μa := volume) hΩ.measurableSet).restrict_image_emb
    hemb L
  rw [Measure.restrict_restrict_of_subset (Subtype.coe_image_subset _ _)] at hp
  rw [F,Sigma.sigma_one,Matrix.trace]
  apply (tendsto_finsetSum Finset.univ (fun i _ => hlim i)).congr'
  filter_upwards [hv.2 L hL] with m hm
  have hcont : ContinuousOn (hessian (v m)) A := by
    apply ConeIntegral.hess_cont
    rintro y ⟨z,hz,rfl⟩
    exact (hm z hz).1
  dsimp only [Function.comp_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
    (f := fun y : Ω => g (x-y.val) * F 1 (v m) y.val) (fun y hy => by rw [hzero y hy,zero_mul])]
  rw [dx,hp.integral_comp hemb (fun y => g (x-y) * F 1 (v m) y)]
  simp only [F,Sigma.sigma_one,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  have hci : ContinuousOn (fun y => hessian (v m) y i i) A :=
    (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)
  exact (hc.continuousOn.mul hci).integrableOn_compact hA

def weight (i : ℕ) (x y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((bump n i).normed volume (x.val - y.val))

theorem reg_kernel (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ)
    (E : CompactExhaustion Ω) (hL : IsCompact L) :
    ∀ᶠ i in atTop, ∀ x ∈ L, ENNReal.ofReal (F 1 (reg E u i) x.val) =
      ∫⁻ y, weight i x y ∂μ := by
  let _ := hu.radon.1
  obtain ⟨P,hP,_,hp⟩ := patch hΩ E hL
  filter_upwards [hp] with i hi x hx
  let g := (bump n i).normed volume
  have hc : Continuous g := ((bump n i).contDiff_normed (n := 3)).continuous
  have hs (y) (hy : x.val - y ∈ tsupport g) : y ∈ Subtype.val '' P := by
    apply hi.2 x hx
    rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right] at hy
    rwa [mem_closedBall,dist_comm,dist_eq_norm]
  have hint : Integrable (fun y : Ω => g (x.val-y.val)) μ :=
    (hc.comp (continuous_const.sub continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hP (fun y hy =>
        Subtype.val_injective.mem_set_image.mp (hs y.val (subset_tsupport _ hy))))
  rw [reg,conv,kernel hΩ hu hP (E.isCompact i) hi.1 (bump n i).contDiff_normed
    (bump n i).hasCompactSupport_normed x.val hs,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (bump n i).nonneg_normed _)]
  rfl

end Hessian.LinearMax
