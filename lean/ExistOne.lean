import ExistGain
import ExistBallBound
import ExistConstTrace
import ExistWeakUnit
import ExistPerronTrace

/-! A constant right-hand side suffices for Theorem 1.4(ii).
For each interior ball we raise a minimizing sequence by solutions whose
constant density majorizes the data on that ball. The mass estimate on
the maximum then gives an upper bound on that ball in the limit. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
open Restriction FixedDomain TW2Bridge
variable {n k : ℕ} {Ω : Set (Point n)}

theorem gain_on_ball (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : OneBalls n k) {f : Point n → ℝ} (hf : Continuous f) {b w : Ω → ℝ}
    (hw : w ∈ competitors k (dataMeasure Ω f) b)
    (a : TW2.Space n) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hsub : coord n '' closedBall a r ⊆ Ω)
    (hfc : ∀ x ∈ coord n '' ball a r, f x ≤ c) :
    let R := (Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r)
    ∃ v ∈ competitors k (dataMeasure Ω f) b, w ≤ v ∧
      hessianMeasure k (liftField v) R ≤ ENNReal.ofReal c * dx Ω R := by
  intro R
  let K := (Subtype.val : Ω → Point n) ⁻¹' (coord n '' closedBall a r)
  have hK : IsCompact K := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    unfold K
    rw [Subtype.image_preimage_coe,inter_eq_self_of_subset_right hsub]
    exact (isCompact_closedBall _ _).image (coord n).continuous
  have hR : IsOpen R := (Poisson.open_ball a r).preimage continuous_subtype_val
  have hcl : IsCompact (closure R) := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono (image_mono ball_subset_closedBall)) hK.isClosed)
  have he : patch R = coord n '' ball a r := by
    rw [patch,hR.interior_eq]
    exact (Subtype.image_preimage_coe _ _).trans (inter_eq_self_of_subset_right
      ((image_mono ball_subset_closedBall).trans hsub))
  obtain ⟨p,hp,hpk,hpm,ht⟩ := constant_trace hk hkn ho R hR hcl
    (by rw [he]; exact h a r hr) c hc w hw.1
  exact constant_gain hk hkn ho hf hR (by rw [he]; exact hfc) hw hp hpk hpm ht

/-- Unlike exact local replacement, this construction uses no local
Dirichlet problem with variable right-hand side. -/
theorem smooth_of_one_balls (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : OneBalls n k) : SmoothDirichlet k Ω := by
  intro f hf hc ht hp
  let _ := ho.1.locallyCompactSpace
  let _ := volume_finite ho
  let _ := data_finite ho hc hf.continuous
  obtain ⟨b,hb,hbk,hbz,hb0,hbB,hbf⟩ := existence_barrier hk hkn ho f hf hc ht hp
  have hbar : b ∈ competitors k (dataMeasure Ω f) b := ⟨hb,hbk,le_rfl,hb0,hbf⟩
  have hfin := cost_finite hbB
  obtain ⟨w,hw,hm⟩ := minimizing_sequence hbar
  obtain ⟨φ,hφ,v,hv,hl⟩ := local_compactness hk hkn ho.1
    (s := fun i => liftField (w i)) (fun i => (hw i).2.1)
    (fun K _ => ⟨cost b,hfin,fun i => local_bound (hw i) K⟩)
  have hs (i : ℕ) : w (φ i) ∈ competitors k (dataMeasure Ω f) b := hw _
  obtain ⟨hv₁,hv₂⟩ := limit_bounds hk hkn ho.1 hbar hs hv hl
  refine ⟨v,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le hbz tendsto_const_nhds hv₁ hv₂,?_,?_⟩
  · obtain ⟨C,hC⟩ := hbB
    refine ⟨|C|,fun x => ⟨?_,?_⟩⟩
    · exact (EReal.coe_le_coe_iff.mpr ((neg_le_neg (le_abs_self C)).trans (hC x))).trans (hv₁ x)
    · exact (hv₂ x).trans (EReal.coe_nonneg.mpr (abs_nonneg C))
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  refine le_antisymm (density_of_ball_bound ho.1 _ (C.graph hv).radon f hf.continuous hp ?_) ?_
  · intro a r c hr hc' hsub hfc
    let R := (Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r)
    have hr' : IsOpen R := (Poisson.open_ball a r).preimage continuous_subtype_val
    choose t ht' hle hmass using fun i =>
      gain_on_ball hk hkn ho h hf.continuous (hs i) a r c hr hc' hsub hfc
    have htlim := improved_limit hbar hfin hs ht' hle (hm.comp hφ.tendsto_atTop) hl
    have hweak := C.continuity (fun i => (ht' i).2.1) hv htlim
    exact (hweak.2 R hr').trans (liminf_le_of_frequently_le
      (Eventually.of_forall hmass).frequently)
  · have hweak := C.continuity (fun i => (hs i).2.1) hv hl
    let _ := (Locality.radon_of_compact (dataMeasure Ω f)).2.1
    apply Measure.le_iff.mpr
    intro A hA
    rw [hA.measure_eq_iSup_isCompact (dataMeasure Ω f)]
    refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
    refine le_trans ?_ ((hweak.1 K hK).trans (measure_mono hKA))
    exact le_limsup_of_frequently_le (Eventually.of_forall
      (fun i => Measure.le_iff'.mp (hs i).2.2.2.2 K)).frequently

/-- The only ball hypothesis has density one and polynomial boundary
data on the unit sphere. No classical regularity is required. -/
theorem existence_of_one_unit (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : OneUnit n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_smooth hk hkn ho
    (smooth_of_one_balls hk hkn ho (one_balls_of_unit hk hkn h)) μ

theorem existence_of_perron_measure (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hm : PerronMeasure (Fin (n-1)) k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_one_unit hk hkn ho (one_unit_of_perron hk hkn hm) μ

end Hessian.Verified
