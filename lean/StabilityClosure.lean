import StabilityClosureTest
import StabilityClosureLimit

/-! Closure on an arbitrary open set under local L¹ convergence.
No global upper bound or common compact support is required. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Hessian.Verified
open Reg TW2Bridge

/-- A local L¹ limit of functions smooth and k-convex eventually on each compact
subset has a proper k-convex representative. Only local integrability of the
real-valued limit is needed. -/
theorem smooth_closure {n k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen Ω) {p : ℕ → Point n → ℝ} {f : Point n → ℝ}
    (hp : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ 2 (p i) x ∧ closedCone k (hessian (p i) x))
    (hi : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → IntegrableOn f K volume)
    (hl : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω →
      Tendsto (fun i => ∫ x in K, |p i x - f x|) atTop (𝓝 0)) :
    ∃ v : FieldOn Ω, Phi k v ∧ ∀ᵐ x ∂dx Ω, v x = ↑(f x.val) := by
  let e := coord n
  let U := e ⁻¹' Ω
  have hU : IsOpen U := ho.preimage e.continuous
  have cover {K} (h : K ⊆ U) : e '' K ⊆ Ω := image_subset_iff.mpr h
  have emb := e.toHomeomorph.measurableEmbedding
  have em (K : Set (TW2.Space n)) :
      MeasurePreserving e (volume.restrict K) (volume.restrict (e '' K)) :=
    (coord_volume n).restrict_image_emb emb K
  have hE : (∀ x ∈ U, relaxed (fun i => p i ∘ e) x ≠ ⊤) ∧
      ∀ᵐ x ∂volume.restrict U, relaxed (fun i => p i ∘ e) x = ↑(f (e x)) := by
    refine Closure.euclidean_identification (f := f ∘ e) hU ?_ ?_ ?_
    · intro K hK hs
      filter_upwards [hp _ (hK.image e.continuous) (cover hs)] with i h x hx
      obtain ⟨hd,hc⟩ := h (e x) (mem_image_of_mem _ hx)
      exact ⟨hd.comp x e.contDiff.contDiffAt, by
        rw [show e = coord n from rfl, F_comp]
        exact hc 1 le_rfl hk⟩
    · intro K hK hs
      have hf := hi _ (hK.image e.continuous) (cover hs)
      exact ((em K).integrable_comp hf.aestronglyMeasurable).mpr hf
    · intro K hK hs
      refine (hl _ (hK.image e.continuous) (cover hs)).congr' (Eventually.of_forall fun i => ?_)
      exact ((em K).integral_comp emb (fun y => |p i y - f y|)).symm
  have he (x : Point n) : relaxed (fun i => p i ∘ e) (e.symm x) = relaxed p x := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.apply_symm_apply]
      using relaxed_homeomorph e.toHomeomorph p (e.symm x)
  have mem (x) (hx : x ∈ Ω) : e.symm x ∈ U := by
    show e (e.symm x) ∈ Ω
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hn (x) (hx : x ∈ Ω) : relaxed p x ≠ ⊤ := he x ▸ hE.1 _ (mem x hx)
  have hvol : MeasurePreserving e.symm (volume.restrict Ω) (volume.restrict U) := by
    have heq : e.symm '' Ω = U := by
      ext x
      exact ⟨fun ⟨y,hy,hx⟩ => hx ▸ mem y hy,
        fun h => ⟨e x,h,e.symm_apply_apply x⟩⟩
    rw [← heq]
    exact (coord_symm_volume n).restrict_image_emb e.symm.toHomeomorph.measurableEmbedding Ω
  have hfc : ∀ᵐ x ∂volume.restrict Ω, relaxed p x = ↑(f x) := by
    filter_upwards [hvol.quasiMeasurePreserving.ae hE.2] with x hx
    rwa [he,ContinuousLinearEquiv.apply_symm_apply] at hx
  have hf : ∀ᵐ x ∂dx Ω, relaxed p x.val = ↑(f x.val) :=
    (measurePreserving_subtype_coe ho.measurableSet).quasiMeasurePreserving.ae hfc
  refine ⟨fun x => relaxed p x.val,Closure.local_phi hk hkn ho hp hn ?_,hf⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact EReal.coe_ne_bot _

end Hessian.Verified
