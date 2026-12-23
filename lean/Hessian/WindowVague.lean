import Hessian.WindowSelect
import Hessian.WindowLp
import Hessian.WindowTest
import Hessian.BallMass
import Hessian.SpaceLift

/-! Passage to the limit for Hessian measures on expanding balls. For each
test we choose one smooth sequence, use its local L¹ convergence to identify
the graph, and then discard the vanishing error on that test. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional Zoom Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "B" => ball (0 : Space ι)
variable {u : ℕ → Space ι → ℝ} {μ : ℕ → Measure (Space ι)} {f : Space ι → ℝ}

private theorem window_select_limit (hu : expands (onBall (ι := ι) k) u μ)
    (hl : Rescaling.LocalL1 (balls volume) u f)
    {ψ : Y → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∃ p : ℕ → Y → ℝ,
      (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i)) ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x - f x|) atTop (𝓝 0)) ∧
      Tendsto (fun i => dist (∫ x, ψ x * op k (p i) x) (∫ x, ψ x ∂μ i)) atTop (𝓝 0) := by
  have hi (i : ℕ) := dyadic_local (fun l => hl.seq l i)
  obtain ⟨p,hp,ha,ht⟩ := window_select hu hi hc hs
  refine ⟨p,hp,?_,ht⟩
  intro R hR
  have hm := (ha R hR).add (dyadic_conv hl R)
  rw [add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hp (R+1) (by positivity)] with i hpi
  exact abs_triangle (window_integrable hpi (lt_add_one R))
    (((hi i).integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)
    (((dyadic_local hl.lim).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall)

/-- For the existence of an admissible representative, the zero test suffices. -/
theorem window_limit (hu : expands (onBall (ι := ι) k) u μ)
    (hl : Rescaling.LocalL1 (balls volume) u f) :
    ∃ p : ℕ → Y → ℝ,
      (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i)) ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x - f x|) atTop (𝓝 0)) := by
  obtain ⟨p,hp,ha,_⟩ := window_select_limit hu hl (ψ := 0) continuous_zero HasCompactSupport.zero
  exact ⟨p,hp,ha⟩

private theorem window_approx {p : ℕ → Y → ℝ}
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i))
    (ha : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x - f x|) atTop (𝓝 0))
    (hi : LocallyIntegrable f volume) (hf : realAdmissible k f) :
    Hessian.Approximates k (representative k f ∘ spaceChart ι) (fun i => p i ∘ plane ι) := by
  have he := (space_volume ι).quasiMeasurePreserving.ae (representative_spec hf).2
  constructor
  · intro K hK
    obtain ⟨r,hr⟩ := (hK.image (spaceChart ι).continuous).isBounded.subset_ball 0
    let R := max r 1
    have hR : 0 < R := lt_max_of_lt_right zero_lt_one
    have hs : K ⊆ (spaceChart ι) ⁻¹' B R :=
      image_subset_iff.mp (hr.trans (ball_subset_ball (le_max_left _ _)))
    have ht := ENNReal.tendsto_ofReal (ha R hR)
    rw [ENNReal.ofReal_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hp (R+1) (by positivity)] with i hpi
    have hfi := (hi.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
    have hd : IntegrableOn (fun y => |p i y - f y|) (B R) volume :=
      ((window_integrable hpi (lt_add_one R)).sub hfi).abs
    rw [ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => abs_nonneg _),
      ← ((space_volume ι).restrict_preimage measurableSet_ball).lintegral_comp_emb
        (spaceChart ι).measurableEmbedding]
    refine le_trans (lintegral_mono_set hs) (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [ae_restrict_of_ae he] with x hx
    simp only [Function.comp_apply,hx,EReal.toReal_coe]
    rfl
  · intro K hK
    obtain ⟨r,hr⟩ := (hK.image (spaceChart ι).continuous).isBounded.subset_ball 0
    filter_upwards [hp (max r 1) (lt_max_of_lt_right zero_lt_one)] with i hpi x hx
    have hmem : plane ι x.val ∈ B (max r 1) :=
      ball_subset_ball (le_max_left _ _) (hr (mem_image_of_mem _ hx))
    obtain ⟨hc,hcone⟩ := hpi _ hmem
    refine ⟨hc.comp _ (plane ι).contDiff.contDiffAt,?_⟩
    rw [plane_d2]
    exact hcone.2

/-- Vague convergence follows from local L¹ convergence and the graph
property on all fixed balls, eventually along the sequence. -/
theorem window_vague (hk : 1 ≤ k) (hkn : k ≤ N) (hu : expands (onBall (ι := ι) k) u μ)
    (hl : Rescaling.LocalL1 (balls volume) u f) (hf : realAdmissible k f) :
    Tangent.Vague μ (realMeasure k f) := by
  intro ψ hc hs
  obtain ⟨p,hp,ha,ht⟩ := window_select_limit hu hl hc hs
  have hg := hessian_graph hk hkn isOpen_univ
    (show Phi k (representative k f ∘ spaceChart ι) from (representative_spec hf).1)
  have hw := window_approx hp ha (dyadic_local hl.lim) hf
  have h := window_test hk isOpen_univ hg hw (hc.comp (spaceChart ι).continuous)
    (hs.comp_homeomorph (spaceChart ι))
  refine Tendsto.congr_dist ?_ ht
  rw [realMeasure,spaceMeasure,(spaceChart ι).measurableEmbedding.integral_map]
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [← (space_volume ι).integral_comp (spaceChart ι).measurableEmbedding]
  simp only [F,plane_d2,op,Function.comp_apply]
  rfl

end Hessian.Reg
