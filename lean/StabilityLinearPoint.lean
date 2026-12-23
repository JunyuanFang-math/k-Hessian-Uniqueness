import StabilityRadial
import StabilityLinearSmooth

/-! The linear endpoint. Transfer the uniform small-set estimate from
the Euclidean coordinates of the radial integral to the product coordinates
of the Hessian equation. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Verified
open TW2Bridge

/-- The bound is uniform over compactly supported nonnegative smooth
differences with a common bound on the L¹ norm of their Laplacian. -/
theorem linear_point_bound {n : ℕ} {Ω : Set (Point n)} (hn : 1 ≤ n)
    (hΩ : Bornology.IsBounded Ω) (M ε : ℝ) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point n → ℝ, ContDiff ℝ 2 g → (∀ x, 0 ≤ g x) →
      (∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, g x = 0) →
      (∫ x, |F 1 g x|) ≤ M → ∀ E : Set (Point n), IsCompact E →
      (∫ x in E, g x) ≤ ε + C * volume.real E := by
  obtain ⟨B,hB,hb⟩ := linear_smooth_bound hn hΩ M hM
  obtain ⟨C,hC,hc⟩ := radial_bound (n := n) M B ε hM hB he
  refine ⟨C,hC,?_⟩
  rintro g hg hg0 ⟨K,hK,hKΩ,hz⟩ hm E hE
  have hgb := hb g hg hg0 ⟨K,hK,hKΩ,hz⟩ hm
  obtain ⟨hi,hF⟩ := linear_integrable hK hg hz
  have hp := coord_volume n
  have emb := (coord n).toHomeomorph.measurableEmbedding
  have heq : TW2.F 1 (g ∘ coord n) = F 1 g ∘ coord n := funext (F_comp 1 g)
  have hI : Integrable (TW2.F 1 (g ∘ coord n)) := by
    rw [heq]
    exact (hp.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hM' : (∫ x, |TW2.F 1 (g ∘ coord n) x|) ≤ M := by
    rw [heq]
    exact (hp.integral_comp emb (fun y => |F 1 g y|)).le.trans hm
  have hB' : (∫ x, |g (coord n x)|) ≤ B :=
    (hp.integral_comp emb (fun y => |g y|)).le.trans hgb
  have hE' : IsCompact (coord n ⁻¹' E) := by
    have hsub : coord n ⁻¹' E = (coord n).symm '' E := by
      ext x
      exact ⟨fun h => ⟨coord n x,h,(coord n).symm_apply_apply x⟩,
        fun ⟨y,hy,hx⟩ => hx ▸ show coord n ((coord n).symm y) ∈ E by simpa⟩
    rw [hsub]
    exact hE.image (coord n).symm.continuous
  have h := hc (g ∘ coord n) (hg.comp (coord n).contDiff)
    ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi) hI hB' hM' _ hE'
  have hmE := hp.restrict_preimage hE.measurableSet
  have hV : volume.real (coord n ⁻¹' E) = volume.real E := by
    simpa only [setIntegral_one_eq_measureReal] using hmE.integral_comp emb (fun _ => (1 : ℝ))
  simpa only [Function.comp_apply,hV,hmE.integral_comp emb g] using h

end Hessian.Verified
