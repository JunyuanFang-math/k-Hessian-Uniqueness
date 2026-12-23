import Hessian.ApproxBarrier
import Hessian.ApproxSeparation

/-! Patching the local gap convolutions into a single approximating sequence. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
open Mollification

variable {n k : ℕ} {Ω U : Set (Point n)} {u : FieldOn Ω}

/-- The local L¹ argument for the exhaustion requires only compact integrability. -/
private theorem local_reg_L1 (hΩ : IsOpen Ω) (E : CompactExhaustion Ω)
    (hint : ∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) :
    LocalL1 (dx Ω) (fun i x => ↑(reg E u i x.val)) u := by
  intro K hk
  obtain ⟨L,hl,hkl,hev⟩ := patch hΩ E hk
  let g := Extension.real Subtype.val L u
  have hg : Integrable g := Extension.integrable hΩ.isOpenEmbedding_subtypeVal
    (hΩ.isOpenEmbedding_subtypeVal.measurableEmbedding.map_comap volume) hl (hint L hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (conv_L1 hg)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  refine le_trans ?_ (setLIntegral_le_lintegral (Subtype.val '' K) _)
  rw [SmoothIBP.volume_patch hΩ hk]
  exact le_of_eq (setLIntegral_congr_fun hk.measurableSet fun x hx => by
    dsimp [g]
    rw [local_reg hΩ E i hi.1 (hi.2 x hx), Extension.real_image hΩ.isOpenEmbedding_subtypeVal (hkl hx)])

/-- The two convolutions agree up to the constant C on balls inside the patch.
The argument excludes the pole set before taking real representatives. -/
private theorem reg_gap (hΩ : IsOpen Ω) (hu : Phi k u)
    (E : CompactExhaustion Ω) (hU : U ⊆ Ω) {C : ℝ}
    (hup : ∀ y : Ω, y.val ∈ U → u y ≤ ↑C)
    (hi : Integrable (fun y => (gap u C hU y).toReal))
    (hf : ∀ᵐ y ∂volume, gap u C hU y ≠ ∞)
    {i : ℕ} (hUi : U ⊆ Subtype.val '' E i) {x : Point n}
    (hx : closedBall x (bump n i).rOut ⊆ U) :
    reg E u i x = C - conv i (fun y => (gap u C hU y).toReal) x := by
  let ψ := (bump n i).normed volume
  let f := fun y => (gap u C hU y).toReal
  have hprod : Integrable (fun y => ψ y * f (x-y)) := existsAt hi i x
  have hψ : Integrable (fun y => ψ y * C) := (bump n i).integrable_normed.mul_const C
  calc
    _ = ∫ y, ψ y * C - ψ y * f (x-y) := by
      unfold reg conv
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae hf]
        with y hy
      change ψ y * Extension.real Subtype.val (E i) u (x-y) = ψ y * C - ψ y * f (x-y)
      by_cases hz : ψ y = 0
      · simp [hz]
      have ht : y ∈ Function.support ((bump n i).normed volume) := hz
      rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ht
      have hxy : x - y ∈ U := hx (by
        rw [mem_closedBall, dist_eq_norm_sub', sub_sub_cancel]
        exact ht.le)
      obtain ⟨z, hzE, hzv⟩ := hUi hxy
      change gap u C hU (x - y) ≠ ∞ at hy
      rw [← hzv] at hy hxy ⊢
      have hbot : u z ≠ ⊥ := by
        intro he
        simp only [gap, dite_eq_left hxy, Subtype.coe_eta, he, EReal.coe_sub_bot,
          EReal.toENNReal_top, ne_eq, not_true_eq_false] at hy
      have hle : (u z).toReal ≤ C := by
        simpa only [EReal.toReal_coe] using
          EReal.toReal_le_toReal (hup z hxy) hbot (EReal.coe_ne_top C)
      dsimp only [f]
      rw [Extension.real_image hΩ.isOpenEmbedding_subtypeVal hzE,
        real_gap hu hU z hxy hbot, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      ring
    _ = _ := by
      rw [integral_sub hψ hprod, integral_mul_const, show (∫ y, ψ y) = 1 from
        (bump n i).integral_normed, one_mul]
      rfl

theorem hessian_const_sub {f g : Point n → ℝ} {C : ℝ} {x : Point n}
    (he : f =ᶠ[𝓝 x] fun y => C - g y) : hessian f x = -hessian g x := by
  have hd : fderiv ℝ (fun y => C - g y) = -fderiv ℝ g := by
    funext y
    exact fderiv_const_sub C
  ext i j
  simp only [hessian, Matrix.of_apply, Matrix.neg_apply,
    (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), hd, fderiv_neg, neg_apply]

/-- Use one sequence on the whole domain. On each compact set its Hessian
eventually coincides with the negative Hessian of the smoothed local gap. -/
theorem approx_of_gap_cone (hΩ : IsOpen Ω) (hu : Phi k u)
    (hfin : ∀ᵐ x ∂dx Ω, u x ≠ ⊥)
    (hint : ∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω))
    (hcone : ∀ (U : Set (Point n)) (hU : U ⊆ Ω), IsOpen U → IsCompact (closure U) →
      closure U ⊆ Ω → ∃ C : ℝ, (∀ y : Ω, y.val ∈ U → u y ≤ ↑C) ∧
      ∀ (i : ℕ) (x : Point n), closedBall x (bump n i).rOut ⊆ U →
        closedCone k (-hessian (conv i (fun y => (gap u C hU y).toReal)) x)) :
    ∃ v, Approximates k u v := by
  let _ := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  refine ⟨reg E u, local_reg_L1 hΩ E hint, ?_⟩
  intro K hk
  obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hk
  let U := Subtype.val '' interior (E (j+1))
  have ho : IsOpen U := hΩ.isOpenMap_subtype_val _ isOpen_interior
  have he : IsCompact (Subtype.val '' E (j+1)) :=
    (E.isCompact (j+1)).image continuous_subtype_val
  have hsub : U ⊆ Subtype.val '' E (j+1) := image_mono interior_subset
  have hcl : closure U ⊆ Subtype.val '' E (j+1) := closure_minimal hsub he.isClosed
  have hc : IsCompact (closure U) := he.of_isClosed_subset isClosed_closure hcl
  have hclΩ : closure U ⊆ Ω := hcl.trans (Subtype.coe_image_subset _ _)
  have hU : U ⊆ Ω := subset_closure.trans hclΩ
  obtain ⟨C, hup, hadm⟩ := hcone U hU ho hc hclΩ
  obtain ⟨hi, hf⟩ := gap_integrable hΩ hu hfin hint ho hc hclΩ hU C
  obtain ⟨δ, hδ, hd⟩ := (hk.image continuous_subtype_val).exists_thickening_subset_open ho
    (image_mono (hj.trans (E.subset_interior_succ j)))
  filter_upwards [eventually_ge_atTop (j+1), (shrink (n := n)).eventually_lt_const (half_pos hδ)]
    with i hij hr
  intro x hx
  have hext : Integrable (Extension.real Subtype.val (E i) u) :=
    Extension.integrable hΩ.isOpenEmbedding_subtypeVal
      (hΩ.isOpenEmbedding_subtypeVal.measurableEmbedding.map_comap volume)
      (E.isCompact i) (hint _ (E.isCompact i))
  refine ⟨(smooth hext i).contDiffAt.of_le (by norm_num), ?_⟩
  have hnear (z : Point n) (hz : z ∈ ball x.val (δ / 2)) :
      closedBall z (bump n i).rOut ⊆ U := by
    intro y hy
    apply hd
    refine mem_thickening_iff.mpr ⟨x.val, ⟨x, hx, rfl⟩, ?_⟩
    linarith [dist_triangle y z x.val, mem_closedBall.mp hy, mem_ball.mp hz]
  have heq : reg E u i =ᶠ[𝓝 x.val] fun z =>
      C - conv i (fun y => (gap u C hU y).toReal) z := by
    filter_upwards [ball_mem_nhds x.val (half_pos hδ)] with z hz
    exact reg_gap hΩ hu E hU hup hi hf (hsub.trans (image_mono (E.subset hij))) (hnear z hz)
  rw [hessian_const_sub heq]
  exact hadm i x.val (hnear x.val (mem_ball_self (half_pos hδ)))

end Hessian.Approx
