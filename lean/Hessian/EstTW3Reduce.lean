import Hessian.EstOrderDef
import Hessian.EstTW3Upper
import Hessian.EstTW3Test
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Reduction of the open-set inequality to a comparison of weighted
integrals. On the support of the cutoff the quadratic correction is at
most a fixed multiple of the linear term. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality

variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}

private lemma order_cutoff (hD : IsOpen D) {K U : Set D} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Set D, IsCompact L ∧ L ⊆ U ∧ ∃ χ : Point n → ℝ,
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ K, χ x.val = 1) ∧ ∀ x ∉ L, χ x.val = 0 := by
  let _ := hD.locallyCompactSpace
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  have ho := hD.isOpenMap_subtype_val _ (isOpen_interior (s := L))
  obtain ⟨χ,hχ,hpos,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) ho
    (hK.image continuous_subtype_val).isClosed (image_mono hKL)
  have hc := hL.image continuous_subtype_val
  have ht : tsupport χ ⊆ Subtype.val '' L :=
    closure_minimal (hs.subset.trans (image_mono interior_subset)) hc.isClosed
  refine ⟨L,hL,hLU,χ,hχ,hasCompactSupport_def.mpr
    (hc.of_isClosed_subset (isClosed_tsupport _) ht), ht.trans (Subtype.coe_image_subset D L),
    fun x => hpos (mem_range_self x), fun x hx => (h1 _).mp ⟨x,hx,rfl⟩, ?_⟩
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  rintro h
  obtain ⟨y,hy,he⟩ := ht h
  exact hx (Subtype.val_injective he ▸ hy)

private lemma order_small {α β : ℝ≥0∞} (h : α < β) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (1 + δ * M) * α + ENNReal.ofReal δ < β := by
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ * M)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ => ENNReal.ofReal (1 + δ * M)) :=
      ENNReal.continuous_ofReal.comp (show Continuous (fun δ : ℝ => 1 + δ * M) by fun_prop)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  have hz : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (ENNReal.continuous_ofReal.tendsto 0)
  have hlim := (ENNReal.Tendsto.mul_const (b := α) ht (.inl one_ne_zero)).add hz
  rw [one_mul,add_zero] at hlim
  exact (Eventually.and (eventually_mem_nhdsWithin) (hlim.eventually_lt_const h)).exists

private lemma order_limit {ρ : ℕ → Measure D} {μ : Measure D} [IsFiniteMeasureOnCompacts μ]
    (hw : LocalWeak ρ μ) (hρ : ∀ i, IsFiniteMeasureOnCompacts (ρ i))
    {K L : Set D} (hK : IsCompact K) (hL : IsCompact L)
    {f : D → ℝ≥0∞} {φ : D → ℝ} (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x)
    (hs : ∀ x ∉ L, φ x = 0) (hf : ∀ x ∈ K, f x ≤ ENNReal.ofReal (φ x))
    {A : ℝ} (ha : ∀ᶠ l in atTop, (∫ x, φ x ∂ρ l) ≤ A) :
    μ.withDensity f K ≤ ENNReal.ofReal A := by
  have hp : HasCompactSupport φ := HasCompactSupport.intro hL hs
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) hp
  have ht := hw.tendsto_test hρ hc hp hn
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_of_tendsto ht ha))
  rw [withDensity_apply _ hK.measurableSet, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall hn)]
  exact (setLIntegral_mono (ENNReal.continuous_ofReal.comp hc).measurable hf).trans
    (setLIntegral_le_lintegral _ _)

private lemma order_upper {μ : Measure D} [IsFiniteMeasureOnCompacts μ]
    {U L : Set D} (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    {φ : D → ℝ} (hc : Continuous φ) (hn : ∀ x, 0 ≤ φ x) (hs : ∀ x ∉ L, φ x = 0)
    {r : D → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hu : ∀ x ∈ L, ENNReal.ofReal (φ x) ≤ A * r x) :
    ENNReal.ofReal (∫ x, φ x ∂μ) ≤ A * μ.withDensity r U := by
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.intro hL hs)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    withDensity_apply _ hU.measurableSet, ← lintegral_const_mul' A r hA,
    ← lintegral_indicator hU.measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ L
  · rw [indicator_of_mem (hLU hx)]
    exact hu x hx
  · simp only [hs x hx, ENNReal.ofReal_zero]
    exact bot_le

theorem TW3_lower_of_order (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v)) (h : WeightedOrder k N) :
    TW3Lower k N := by
  intro a b f g hf hg ha hb hn hbound U hU
  let _ := hD.locallyCompactSpace
  let _ := (graph hg).radon.1
  let ν := (N g).withDensity (fun x => (f x).toENNReal)
  have hν : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    obtain ⟨C,hC⟩ := hbound K hK
    unfold ν
    rw [withDensity_apply _ hK.measurableSet]
    refine (setLIntegral_mono (g := fun _ => (C : EReal).toENNReal) measurable_const
      (fun x hx => EReal.toENNReal_le_toENNReal (hC x hx))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr
      (EReal.toENNReal_ne_top_iff.mpr (EReal.coe_ne_top _))) hK.measure_lt_top
  let _ := (radon_of_compact ν).2.1
  rw [hU.measurableSet.measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨L,hL,hLU,χ,hχ,hχc,hχD,hχb,hχK,hχL⟩ := order_cutoff hD hK hU hKU
  let r (i : ℕ) (x : D) := (a i x).toReal
  have hr (i) : Continuous (r i) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (EReal.tendsto_toReal ((ha.admissible i).noTop x) (ha.finite i x)).comp
      ((ha.cont i).tendsto x)
  have hrn (i) (x : D) : 0 ≤ r i x :=
    EReal.toReal_nonneg ((hn x).trans (ha.limit_le i x))
  obtain ⟨M,hM⟩ := hL.bddAbove_image (hr 0).continuousOn
  have hub (i) (x) (hx : x ∈ L) : r i x ≤ |M| := by
    have hi := EReal.toReal_le_toReal (ha.mono (Nat.zero_le i) x) (ha.finite i x)
      ((ha.admissible 0).noTop x)
    exact hi.trans ((hM ⟨x,hx,rfl⟩).trans (le_abs_self _))
  refine (le_liminf_iff).mpr fun α hα => ?_
  obtain ⟨δ,hδ,hsmall⟩ := order_small hα |M|
  filter_upwards [h hf hg ha hb hn χ hχ hχc hχD δ hδ δ hδ] with i hi
  let φ (x : D) := (χ x.val)^2 * (r i x + δ * (r i x)^2)
  have hc : Continuous φ := ((hχ.continuous.comp continuous_subtype_val).pow 2).mul
    ((hr i).add (continuous_const.mul ((hr i).pow 2)))
  have hp (x) : 0 ≤ φ x :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hrn i x) (mul_nonneg hδ.le (sq_nonneg _)))
  have hs (x) (hx : x ∉ L) : φ x = 0 := by simp [φ,hχL x hx]
  have hfK (x) (hx : x ∈ K) : (f x).toENNReal ≤ ENNReal.ofReal (φ x) := by
    refine (EReal.toENNReal_le_toENNReal (ha.limit_le i x)).trans ?_
    rw [EReal.toENNReal_of_ne_top ((ha.admissible i).noTop x)]
    apply ENNReal.ofReal_le_ofReal
    simp only [φ,hχK x hx,one_pow,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg _))
  have hlim : ν K ≤ ENNReal.ofReal ((∫ x, φ x ∂N (b i)) + δ) :=
    order_limit (hb.localWeak hD graph hg) (fun l => (graph (hb.admissible l)).radon.1)
      hK hL hc hp hs hfK ((eventually_ge_atTop i).mono hi)
  have hφ (x) (hx : x ∈ L) :
      ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (1 + δ * |M|) * (a i x).toENNReal := by
    rw [EReal.toENNReal_of_ne_top ((ha.admissible i).noTop x),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + δ * |M|)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_of_le_one_left (add_nonneg (hrn i x) (mul_nonneg hδ.le (sq_nonneg _)))
      (pow_le_one₀ (n := 2) (hχb x.val).1 (hχb x.val).2)).trans ?_
    change r i x + δ * r i x ^ 2 ≤ (1 + δ * |M|) * r i x
    calc
      _ = (1 + δ * r i x) * r i x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left (hub i x hx) hδ.le) _) (hrn i x)
  let _ := (graph (hb.admissible i)).radon.1
  have hupper := order_upper (μ := N (b i)) hU hL hLU hc hp hs
    (r := fun x => (a i x).toENNReal) ENNReal.ofReal_ne_top hφ
  by_contra! he
  exact hsmall.not_ge ((hlim.trans ENNReal.ofReal_add_le).trans
    (add_le_add_left (hupper.trans (mul_le_mul_right he _)) _))

end Hessian.Locality
