import Hessian.EstAdditionPhi
import Hessian.ConeIntegral

/-! Superadditivity from the smooth approximation graph. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Addition
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω} {M : FieldOn Ω → Measure Ω}

private theorem compare_limits (hΩ : IsOpen Ω)
    {ρ σ : ℕ → Measure Ω} {μ ν : Measure Ω}
    (a : LocalWeak ρ μ) (b : LocalWeak σ ν) (hμ : Radon μ) (hν : Radon ν)
    (he : ∀ K : Set Ω, IsCompact K → ∀ᶠ i in atTop, ρ i K ≤ σ i K) : μ ≤ ν := by
  let _ := hΩ.locallyCompactSpace
  let _ := hμ.2.1
  let _ := hν.2.2
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact μ, s.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  obtain ⟨L, hL, hin, hout⟩ := exists_compact_between hK hU (hKs.trans hsU)
  calc
    μ K ≤ μ (interior L) := measure_mono hin
    _ ≤ liminf (fun j => ρ j (interior L)) atTop := a.2 _ isOpen_interior
    _ ≤ liminf (fun j => σ j L) atTop :=
      liminf_le_liminf ((he L hL).mono fun _ hi => (measure_mono interior_subset).trans hi)
    _ ≤ limsup (fun j => σ j L) atTop := liminf_le_limsup
    _ ≤ ν L := b.1 L hL
    _ ≤ ν U := measure_mono hout

private theorem approximate_sum (hkn : k ≤ n) {μ ν : Measure Ω}
    (hu : HasHessian k u μ) (hv : HasHessian k v ν)
    {a b : ℕ → Point n → ℝ} (ha : Approximates k u a) (hb : Approximates k v b) :
    Approximates k (u+v) (fun i => a i+b i) := by
  constructor
  · intro K hK
    have ht := (ha.1 K hK).add (hb.1 K hK)
    simp only [EReal.toReal_coe, add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ha.2 K hK] with i hi
    have hc : ContinuousOn (fun x : Ω => a i x.val) K :=
      fun x hx => ((hi x hx).1.continuousAt.comp
        (continuous_subtype_val (p := fun x => x ∈ Ω)).continuousAt).continuousWithinAt
    have hm : AEMeasurable (fun x : Ω => ENNReal.ofReal |a i x.val - (u x).toReal|)
        ((dx Ω).restrict K) :=
      ((hc.aemeasurable hK.measurableSet).sub
        hu.admissible.upper.measurable.ereal_toReal.aemeasurable).norm.ennreal_ofReal
    simp only [EReal.toReal_coe]
    rw [← lintegral_add_left' hm]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hu.finiteAE, ae_restrict_of_ae hv.finiteAE] with x hx hy
    simp only [Pi.add_apply, EReal.toReal_add (hu.admissible.noTop x) hx
      (hv.admissible.noTop x) hy]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), add_sub_add_comm]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  · intro K hK
    filter_upwards [ha.2 K hK,hb.2 K hK] with i hi hi'
    intro x hx
    obtain ⟨hd,hc⟩ := hi x hx
    obtain ⟨hd',hc'⟩ := hi' x hx
    refine ⟨hd.add hd',?_⟩
    rw [hessian_sum hd hd']
    exact ((admissible hd hc).add (admissible hd' hc') (ConeAddition.mixed hkn)).2

private theorem smooth_sum (hk : 1 ≤ k) (hkn : k ≤ n)
    {a b : Point n → ℝ} {K : Set Ω} (hK : IsCompact K)
    (ha : ∀ x ∈ K, ContDiffAt ℝ 2 a x.val ∧ closedCone k (hessian a x.val))
    (hb : ∀ x ∈ K, ContDiffAt ℝ 2 b x.val ∧ closedCone k (hessian b x.val)) :
    (smoothMeasure k Ω a + smoothMeasure k Ω b) K ≤ smoothMeasure k Ω (a+b) K := by
  have hh : ContinuousOn (hessian a) (Subtype.val '' K) := by
    apply ConeIntegral.hess_cont
    rintro _ ⟨x,hx,rfl⟩
    exact (ha x hx).1
  have hf : ContinuousOn (fun x : Ω => F k a x.val) K := by
    simp only [F, Sigma.sigma_eq]
    exact (MatrixPart.continuous_sigma k).comp_continuousOn
      (hh.comp continuous_subtype_val.continuousOn (mapsTo_image _ _))
  have hm : AEMeasurable (fun x : Ω => ENNReal.ofReal (F k a x.val)) ((dx Ω).restrict K) :=
    (hf.aemeasurable hK.measurableSet).ennreal_ofReal
  simp only [add_apply, smoothMeasure, withDensity_apply _ hK.measurableSet]
  rw [← lintegral_add_left' hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  obtain ⟨hd,hc⟩ := ha x hx
  obtain ⟨hd',hc'⟩ := hb x hx
  simp only [F, hessian_sum hd hd']
  rw [← ENNReal.ofReal_add (hc k hk le_rfl) (hc' k hk le_rfl)]
  exact ENNReal.ofReal_le_ofReal
    (ConeAddition.mixed hkn _ _ (admissible hd hc) (admissible hd' hc') k hk le_rfl)

theorem measure_sum (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {μ ν ρ : Measure Ω}
    (hu : HasHessian k u μ) (hv : HasHessian k v ν) (hs : HasHessian k (u+v) ρ) :
    μ + ν ≤ ρ := by
  let _ := hΩ.locallyCompactSpace
  let _ := hu.radon.1
  let _ := hv.radon.1
  obtain ⟨a,ha⟩ := hu.approx
  obtain ⟨b,hb⟩ := hv.approx
  refine compare_limits hΩ (Locality.weak_add (hu.weak _ ha) (hv.weak _ hb))
    (hs.weak _ (approximate_sum hkn hu hv ha hb)) (Locality.radon_add μ ν) hs.radon ?_
  intro K hK
  filter_upwards [ha.2 K hK,hb.2 K hK] with i hi hi'
  exact smooth_sum hk hkn hK hi hi'

private theorem measure_scale (hΩ : IsOpen Ω) {μ ν : Measure Ω} {t : ℝ} (ht : 0 < t)
    (hu : HasHessian k u μ) (hs : HasHessian k (fun x => (t : EReal) * u x) ν) :
    ν = ENNReal.ofReal t ^ k • μ := by
  let _ := hΩ.locallyCompactSpace
  let _ := hu.radon.1
  have hf : ENNReal.ofReal t ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasureOnCompacts (ENNReal.ofReal t ^ k • μ) :=
    ⟨fun _ hK => ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hf) hK.measure_lt_top⟩
  obtain ⟨f,ha⟩ := hu.approx
  have h := hs.weak _ (Homogeneity.approximate ha ht.le)
  simp_rw [Homogeneity.smooth k Ω _ ht.le] at h
  exact h.unique ((hu.weak _ ha).scale
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne') hf) hs.radon (Locality.radon_of_compact _)

/-- The addition input to the comparison argument follows from the graph alone. -/
theorem addition (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hg : ∀ {u : FieldOn Ω}, Phi k u → HasHessian k u (M u))
    {u : FieldOn Ω} {z : Ω → ℝ} (hu : Phi k u) (hz : Phi k (liftField z)) (t : ℝ) (ht : 0 < t) :
    Phi k (perturb u t z) ∧ M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z) := by
  have hv := hz.positive_multiple ht
  have hs := phi_sum hk hkn hΩ hu hv
  have he : perturb u t z = u + fun x => (t : EReal) * liftField z x := by
    funext x
    exact congrArg (u x + ·) (EReal.coe_mul _ _)
  rw [he, ← measure_scale hΩ ht (hg hz) (hg hv)]
  exact ⟨hs, measure_sum hk hkn hΩ (hg hu) (hg hv) (hg hs)⟩

end Hessian.Addition
