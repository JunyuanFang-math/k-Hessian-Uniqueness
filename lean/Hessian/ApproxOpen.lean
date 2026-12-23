import Hessian.ConvolvedCone
import Hessian.Locality

/-! Open-set locality follows from the smooth graph. On every compact
subset of the open set, common mollifications eventually have the same
Hessian. The two local weak bounds then identify the restricted limits. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Approx

private theorem weak_open_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [LocallyCompactSpace X] {μ ν : Measure X}
    {a b : ℕ → Measure X} (ha : LocalWeak a μ) (hb : LocalWeak b ν)
    (hμ : Radon μ) (hν : Radon ν) {S : Set X} (ho : IsOpen S)
    (he : ∀ L : Set X, IsCompact L → L ⊆ S → ∀ᶠ i in atTop, a i L = b i L) :
    μ.restrict S ≤ ν.restrict S := by
  let _ := hμ.2.1
  let _ := hν.2.2
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (hs.inter ho.measurableSet).measure_eq_iSup_isCompact μ, (s ∩ S).measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK (hU.inter ho)
    (subset_inter (hKs.trans hsU) (hKs.trans inter_subset_right))
  calc
    μ K ≤ μ (interior L) := measure_mono hin
    _ ≤ liminf (fun i => a i (interior L)) atTop := ha.2 _ isOpen_interior
    _ ≤ liminf (fun i => b i L) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [he L hL (hout.trans inter_subset_right)] with i hi
      exact (measure_mono interior_subset).trans_eq hi
    _ ≤ limsup (fun i => b i L) atTop := liminf_le_limsup
    _ ≤ ν L := hb.1 L hL
    _ ≤ ν U := measure_mono (hout.trans inter_subset_left)

variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω} {S : Set Ω}
open Mollification

private theorem reg_agrees (hΩ : IsOpen Ω) (E : CompactExhaustion Ω)
    (ho : IsOpen S) (he : EqOn u v S) (L : Set Ω) (hc : IsCompact L) (hl : L ⊆ S) :
    ∀ᶠ i in atTop, smoothMeasure k Ω (reg E u i) L = smoothMeasure k Ω (reg E v i) L := by
  obtain ⟨δ,hδ,hsub⟩ := (hc.image continuous_subtype_val).exists_thickening_subset_open
    (hΩ.isOpenMap_subtype_val _ ho) (image_mono hl)
  filter_upwards [(shrink (n := n)).eventually_lt_const (half_pos hδ)] with i hi
  have heq (x : Ω) (hx : x ∈ L) : reg E u i =ᶠ[𝓝 x.val] reg E v i := by
    filter_upwards [ball_mem_nhds x.val (half_pos hδ)] with y hy
    apply conv_eq
    intro z hz
    have hm : z ∈ Subtype.val '' S := by
      apply hsub
      refine mem_thickening_iff.mpr ⟨x.val,⟨x,hx,rfl⟩,?_⟩
      linarith [dist_triangle z y x.val, (mem_ball.mp hz).trans hi, mem_ball.mp hy]
    obtain ⟨w,hw,rfl⟩ := hm
    by_cases hw' : w ∈ E i
    · rw [Extension.real_image hΩ.isOpenEmbedding_subtypeVal hw',
        Extension.real_image hΩ.isOpenEmbedding_subtypeVal hw', he hw]
    have hnot : w.val ∉ Subtype.val '' E i := by
      rintro ⟨w',hw'',hval⟩
      exact hw' ((Subtype.ext hval : w' = w) ▸ hw'')
    simp only [Extension.real, Extension.outside hnot]
  rw [smoothMeasure, smoothMeasure, withDensity_apply _ hc.measurableSet,
    withDensity_apply _ hc.measurableSet]
  apply setLIntegral_congr_fun hc.measurableSet
  intro x hx
  simp only [F, hessian, (heq x hx).fderiv.fderiv_eq]

/-- No continuity of either representative is needed on the open set. -/
theorem graph_open_local (hk : k ≤ n) (hΩ : IsOpen Ω)
    {μ ν : Measure Ω} (hu : HasHessian k u μ) (hv : HasHessian k v ν)
    (ho : IsOpen S) (he : EqOn u v S) : μ.restrict S = ν.restrict S := by
  let _ := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  let R := smoothing hΩ E (cone_reg hk hΩ E)
  have ha := hu.weak _ (R.approx hu)
  have hb := hv.weak _ (R.approx hv)
  exact le_antisymm
    (weak_open_le ha hb hu.radon hv.radon ho (reg_agrees hΩ E ho he))
    (weak_open_le hb ha hv.radon hu.radon ho (reg_agrees hΩ E ho he.symm))

theorem open_local {M : FieldOn Ω → Measure Ω} (hk : k ≤ n) (hΩ : IsOpen Ω)
    (hg : ∀ {u}, Phi k u → HasHessian k u (M u)) : Locality.OpenLocal k M := by
  intro u v hu hv _ _ S ho he
  exact graph_open_local hk hΩ (hg hu) (hg hv) ho he

end Hessian.Approx
