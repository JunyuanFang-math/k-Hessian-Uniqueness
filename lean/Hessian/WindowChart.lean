import Hessian.Window
import Hessian.WindowTest
import Hessian.BallMass

/-! Compatibility of the Hessian graph on an open coordinate domain
with the local test formulation used in Lemmas 4.1 and 4.3. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
variable {Ω : Set (Point (Fintype.card (Unit ⊕ ι)))}

omit [DecidableEq ι] in
theorem window_embedding (hΩ : IsOpen Ω) :
    IsOpenEmbedding (fun x : Ω => plane ι x.val) :=
  (plane ι).toHomeomorph.isOpenEmbedding.comp hΩ.isOpenEmbedding_subtypeVal

omit [DecidableEq ι] in
theorem window_volume (hΩ : IsOpen Ω) :
    (dx Ω).map (fun x : Ω => plane ι x.val) =
      volume.restrict (range (fun x : Ω => plane ι x.val)) := by
  have h := ((plane_volume ι).restrict_image_emb (plane ι).toHomeomorph.measurableEmbedding Ω).comp
    (measurePreserving_subtype_coe hΩ.measurableSet)
  rw [show range (fun x : Ω => plane ι x.val) = plane ι '' Ω by
    ext z
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨y,hy,hz⟩ => ⟨⟨y,hy⟩,hz⟩⟩]
  exact h.map_eq

omit [DecidableEq ι] in
private theorem volume_on_image (hΩ : IsOpen Ω) (R : Set Ω) :
    MeasurePreserving (fun x : Ω => plane ι x.val) ((dx Ω).restrict R)
      (volume.restrict ((fun x : Ω => plane ι x.val) '' R)) := by
  let e : Ω → Y := fun x => plane ι x.val
  have h : MeasurePreserving e (dx Ω) (volume.restrict (range e)) :=
    ⟨(window_embedding hΩ).continuous.measurable,window_volume hΩ⟩
  have h' := h.restrict_image_emb (window_embedding hΩ).measurableEmbedding R
  rw [Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h'
  exact h'

private theorem plane_op (p : Point N → ℝ) (x : Point N) :
    op k (p ∘ (plane ι).symm) (plane ι x) = F k p x := by
  have he : p ∘ (plane ι).symm ∘ (plane ι) = p := by funext z; simp
  rw [op,← plane_d2,Function.comp_assoc,he,F]

private theorem window_plane (p : Point N → ℝ) {R : Set Ω}
    (hw : ∀ x ∈ R, ContDiffAt ℝ 2 p x.val ∧ closedCone k (hessian p x.val))
    {y : Y} {s : ℝ} (hs : ball y s ⊆ (fun x : Ω => plane ι x.val) '' R) :
    window k y s (p ∘ (plane ι).symm) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hs hz
  obtain ⟨hc,ha⟩ := hw x hx
  have he : p ∘ (plane ι).symm ∘ (plane ι) = p := by funext u; simp
  constructor
  · have ht : ContDiffAt ℝ 2 p ((plane ι).symm (plane ι x.val)) := by simpa using hc
    exact ht.comp _ (plane ι).symm.contDiff.contDiffAt
  · rw [← plane_d2,Function.comp_assoc,he]
    refine ⟨?_,ha⟩
    ext i j
    exact hc.isSymmSndFDerivAt (by simp) _ _

/-- The same approximation controls the local L¹ error and the selected test.
Only agreement on the chart image of R is used. -/
theorem window_chart (hk : 1 ≤ k) (hΩ : IsOpen Ω) {u : FieldOn Ω} {τ : Measure Ω}
    (hg : HasHessian k u τ) {R : Set Ω} (hR : IsCompact R) {f : Y → ℝ}
    (he : ∀ᵐ x ∂(dx Ω).restrict R, (f (plane ι x.val) : EReal) = u x)
    {y : Y} {r : ℝ} (_hr : 0 < r)
    (hs : ball y r ⊆ (fun x : Ω => plane ι x.val) '' interior R) :
    onBall k y r f ((τ.restrict R).map (fun x => plane ι x.val)) := by
  intro s _ hsr ψ hc _ hsup ε hε
  let e : Ω → Y := fun x => plane ι x.val
  have hem : MeasurableEmbedding e := (window_embedding hΩ).measurableEmbedding
  have hec : Continuous e := (window_embedding hΩ).continuous
  have hsub : ball y s ⊆ e '' R :=
    (ball_subset_ball hsr.le).trans (hs.trans (image_mono interior_subset))
  have hzero (z : Y) (hz : z ∉ e '' R) : ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hsub (hsup h))
  have hzero' (x : Ω) (hx : x ∉ R) : ψ (e x) = 0 :=
    hzero _ (fun he' => hx ((hem.injective.mem_set_image).mp he'))
  have hcomp : HasCompactSupport (ψ ∘ e) :=
    HasCompactSupport.of_support_subset_isCompact hR
      (fun x hx => by_contra fun h => hx (hzero' x h))
  obtain ⟨w,hw⟩ := hg.approx
  have ht := window_test hk hΩ hg hw (hc.comp hec) hcomp
  have hl := (hw.1 R hR).eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨i,⟨hi,hm⟩,ht'⟩ := (((hw.2 R hR).and hl).and ((Metric.tendsto_nhds.mp ht) ε hε)).exists
  rw [Real.dist_eq] at ht'
  let p := w i ∘ (plane ι).symm
  have hp (x : Ω) : p (e x) = w i x.val := by simp [p,e]
  have hv : MeasurePreserving e ((dx Ω).restrict R) (volume.restrict (e '' R)) :=
    volume_on_image hΩ R
  have hcont : ContinuousOn p (e '' R) := by
    rintro _ ⟨x,hx,rfl⟩
    have hc' : ContDiffAt ℝ 2 (w i) ((plane ι).symm (e x)) := by simpa [e] using (hi x hx).1
    exact (hc'.continuousAt.comp (plane ι).symm.continuous.continuousAt).continuousWithinAt
  have hint : IntegrableOn p (e '' R) volume := hcont.integrableOn_compact (hR.image hec)
  refine ⟨p,window_plane _ hi hsub,hint.mono_set hsub,?_,?_⟩
  · have hfi : IntegrableOn f (e '' R) volume := by
      apply (hv.integrable_comp_emb hem).mp
      apply (hg.integrable R hR).integrable.congr
      filter_upwards [he] with x hx
      rw [← hx,EReal.toReal_coe]
      rfl
    have hd : IntegrableOn (fun z => |p z - f z|) (e '' R) volume :=
      (hint.sub hfi).integrable.abs
    refine lt_of_le_of_lt (integral_mono_measure (Measure.restrict_mono_set volume hsub)
      (Eventually.of_forall fun _ => abs_nonneg _) hd) ?_
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => abs_nonneg _),
      ← hv.lintegral_comp_emb hem]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hm
    filter_upwards [he] with x hx
    rw [← hx,EReal.toReal_coe,EReal.toReal_coe,hp]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e '' R)
        (f := fun z => ψ z * op k p z) (fun z hz => by rw [hzero z hz,zero_mul]),
      ← hv.integral_comp hem,hem.integral_map]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := R)
        (f := fun x => (ψ ∘ e) x * F k (w i) x.val)
        (fun x hx => by rw [Function.comp_apply,hzero' x hx,zero_mul]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := ψ ∘ e) hzero'] at ht'
    simp only [p,e,plane_op,Function.comp_apply] at ht' ⊢
    exact ht'

end Hessian.Reg
