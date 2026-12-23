import ExistTaylorDensity
import ExistBallBound

/-! Identification of the Hessian measure from a.e. second-order expansions.
The upper bound on the second differences eliminates the singular part.
We apply the ball comparison on a set of full measure in each direction. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n k : ℕ} {D : Set (Point n)}

namespace Taylor

/-- A version of the covering argument with the hypothesis required only
at almost every center for the measure on the left. -/
theorem compact_ae (ho : IsOpen D) (μ ν : Measure D)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (K : Set D) (hK : IsCompact K)
    (h : ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (chart D ⁻¹' ball (chart D x) r) ≤ ν (chart D ⁻¹' ball (chart D x) r)) :
    μ K ≤ ν K := by
  let _ := ho.locallyCompactSpace
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let _ : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let _ : IsFiniteMeasure (ν.restrict L) := isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
  let e := chart D
  have he := chartEmbed ho
  let S := {x : D | ∀ᶠ r in 𝓝[>] (0 : ℝ),
    μ (e ⁻¹' ball (e x) r) ≤ ν (e ⁻¹' ball (e x) r)}
  have hKS : μ K = μ (K ∩ S) := by
    apply measure_congr
    filter_upwards [h] with x hx
    exact ⟨fun h' => ⟨h',hx⟩,fun h' => h'.1⟩
  rw [hKS]
  apply le_trans _ (measure_mono (show K ∩ S ⊆ K from inter_subset_left))
  suffices ((μ.restrict K).map e) (e '' (K ∩ S)) ≤ ((ν.restrict L).map e) (e '' (K ∩ S)) by
    rwa [he.measurableEmbedding.map_apply,he.measurableEmbedding.map_apply,
      preimage_image_eq _ he.injective, Measure.restrict_eq_self μ inter_subset_left,
      Measure.restrict_eq_self ν (inter_subset_left.trans (hKL.trans interior_subset))] at this
  apply BallBound.measure_le
  rintro a ⟨x,⟨hx,hx'⟩,rfl⟩
  obtain ⟨R,hR,hb⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hx'
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.mp
    ((he.isOpenMap _ isOpen_interior).mem_nhds (mem_image_of_mem e (hKL hx)))
  refine ⟨min R d,lt_min hR hd,fun r hr hr' => ?_⟩
  have hin : e ⁻¹' ball (e x) r ⊆ L := by
    have hsub := (ball_subset_ball (hr'.trans_le (min_le_right _ _)).le).trans hU
    exact (preimage_mono hsub).trans (by rw [preimage_image_eq _ he.injective]; exact interior_subset)
  rw [he.measurableEmbedding.map_apply,he.measurableEmbedding.map_apply,Measure.restrict_eq_self ν hin]
  apply (Measure.restrict_le_self (μ := μ) (s := K) _).trans
  exact hb ⟨hr,hr'.trans_le (min_le_left _ _)⟩

theorem measure_ae (ho : IsOpen D) (μ ν : Measure D) (hμ : Radon μ) (hν : Radon ν)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (t^(n+1)) * μ (chart D ⁻¹' ball (chart D x) r) ≤
        ν (chart D ⁻¹' ball (chart D x) r)) : μ ≤ ν := by
  let _ := hμ.1
  let _ := hμ.2.1
  let _ := hν.1
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  apply le_trans _ (measure_mono hKS)
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (t^(n+1)) * μ K)
      (𝓝[<] 1) (𝓝 (μ K)) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hid.pow (n+1)))
      (b := μ K) (Or.inr hK.measure_lt_top.ne)
  apply le_of_tendsto hlim
  refine (nhdsLT_basis (1:ℝ)).eventually_iff.mpr ⟨0,one_pos,?_⟩
  intro t ht
  let c := ENNReal.ofReal (t^(n+1))
  let _ := IsFiniteMeasureOnCompacts.smul μ (show c ≠ ⊤ from ENNReal.ofReal_ne_top)
  apply compact_ae ho (c • μ) ν K hK
  exact Measure.smul_absolutelyContinuous.ae_le (h t ht.1 ht.2)

end Taylor

/-- A continuous globally semiconcave function whose restriction to D is
k-convex has Hessian measure dx on D if its a.e. Taylor polynomial does. -/
theorem taylor_measure (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen D) {u : Point n → ℝ} (hu : Continuous u)
    (ha : Phi k (liftField (fun x : D => u x.val))) {C : ℝ}
    (hsemi : ∀ x h, u (x+h) + u (x-h) - 2*u x ≤ C*‖h‖^2)
    (hpe : ∀ᵐ x ∂volume.restrict D, PeanoOne k u x) :
    hessianMeasure k (liftField (fun x : D => u x.val)) = dx D := by
  let _ := ho.locallyCompactSpace
  let _ := Locality.finite_dx ho
  have hν := Locality.radon_of_compact (dx D)
  have hμ := (hessian_graph hk hkn ho ha).radon
  have hac := Taylor.absolute hk hkn ho hu ha hsemi
  have hp : ∀ᵐ x ∂dx D, PeanoOne k u (coord n (chart D x)) := by
    have h := (measurePreserving_subtype_coe ho.measurableSet).quasiMeasurePreserving.ae hpe
    simpa only [chart,ContinuousLinearEquiv.apply_symm_apply,dx] using h
  have hD (x : D) : coord n (chart D x) ∈ D := by simp [chart]
  apply le_antisymm
  · apply Taylor.measure_ae ho _ _ hμ hν
    intro t ht ht'
    filter_upwards [hac.ae_le hp] with x hx
    exact (Taylor.density hk hkn ho hu ha (hD x) hx ht ht').mono fun _ h => h.1
  apply Taylor.measure_ae ho _ _ hν hμ
  intro t ht ht'
  filter_upwards [hp] with x hx
  exact (Taylor.density hk hkn ho hu ha (hD x) hx ht ht').mono fun _ h => h.2

end Hessian.Verified
