import Hessian.Multipliers
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian.Locality

/-! Strict branch locality (Lemma 2.1). Use the positive measures on
both sides of a cross-sum, so no subtraction of infinite masses occurs. -/

/-- Exponential weight, taking the value zero at a pole. -/
def exponential (x : EReal) : ℝ≥0∞ := EReal.rec 0 (fun r => ENNReal.ofReal (Real.exp r)) ∞ x

theorem increasing : StrictMono exponential := by
  intro x y h
  cases x using EReal.rec <;> cases y using EReal.rec <;> simp [exponential] at h ⊢
  · exact Real.exp_pos _
  · exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨Real.exp_strictMono h, Real.exp_pos _⟩

theorem finite {x : EReal} (h : x ≠ ⊤) : exponential x ≠ ∞ := (increasing (lt_top_iff_ne_top.mpr h)).ne

private theorem above (a : ℕ → ℝ≥0∞) :
    Tendsto (fun n => ⨆ i ≥ n, a i) atTop (𝓝 (limsup a atTop)) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  exact tendsto_atTop_iInf fun _ _ h =>
    iSup_mono fun i => iSup_mono' fun hi => ⟨le_trans h hi, le_rfl⟩

private theorem below (a : ℕ → ℝ≥0∞) :
    Tendsto (fun n => ⨅ i ≥ n, a i) atTop (𝓝 (liminf a atTop)) := by
  rw [liminf_eq_iSup_iInf_of_nat]
  exact tendsto_atTop_iSup fun _ _ h =>
    iInf_mono fun i => iInf_mono' fun hi => ⟨le_trans h hi, le_rfl⟩

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- Addition preserves both Portmanteau bounds, also for unbounded open sets. -/
theorem weak_add [TopologicalSpace X] {a b : ℕ → Measure X}
    (ha : LocalWeak a μ) (hb : LocalWeak b ν) :
    LocalWeak (fun m => a m + b m) (μ + ν) := by
  constructor
  · intro K hK
    have ht := (above (fun n => a n K)).add (above (fun n => b n K))
    apply le_trans _ (add_le_add (ha.1 K hK) (hb.1 K hK))
    rw [← ht.limsup_eq]
    refine limsup_le_limsup ?_
    exact Eventually.of_forall fun n => add_le_add
      (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl))
      (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl))
  · intro U hU
    have ht := (below (fun n => a n U)).add (below (fun n => b n U))
    apply le_trans (add_le_add (ha.2 U hU) (hb.2 U hU))
    rw [← ht.liminf_eq]
    refine liminf_le_liminf ?_
    exact Eventually.of_forall fun n => add_le_add
      (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl))
      (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl))

def weight (v : FieldOn X) : X → ℝ≥0∞ := exponential ∘ v
def gap (u v : FieldOn X) : X → ℝ≥0∞ := weight (u ⊔ v) - weight v

variable {u v : FieldOn X}

theorem measurable_weight (hv : Measurable v) : Measurable (weight v) :=
  increasing.monotone.measurable.comp hv

theorem measurable_gap (hu : Measurable u) (hv : Measurable v) : Measurable (gap u v) :=
  (measurable_weight (hu.sup hv)).sub (measurable_weight hv)

theorem split (μ : Measure X) (hu : Measurable u) (hv : Measurable v) :
    μ.withDensity (weight (u ⊔ v)) = μ.withDensity (gap u v) + μ.withDensity (weight v) := by
  rw [← withDensity_add_left (measurable_gap hu hv)]
  congr 1
  exact funext fun x =>
    (tsub_add_cancel_of_le (show weight v x ≤ weight (u ⊔ v) x from
      increasing.monotone le_sup_right)).symm

theorem weighted_support (μ : Measure X) (hu : Measurable u) (hv : Measurable v) :
    μ.withDensity (gap u v) = (μ.restrict {x | v x < u x}).withDensity (gap u v) := by
  rw [← withDensity_indicator (measurableSet_lt hv hu)]
  congr 1
  ext x
  by_cases hx : v x < u x
  · exact (indicator_of_mem hx _).symm
  rw [indicator_of_notMem hx]
  simp [gap, weight, sup_eq_right.mpr (not_lt.mp hx)]

theorem cross_sum (hu : Measurable u) (hv : Measurable v)
    (heq : μ.restrict {x | v x < u x} = ν.restrict {x | v x < u x}) :
    μ.withDensity (weight (u ⊔ v)) + ν.withDensity (weight v) =
    ν.withDensity (weight (u ⊔ v)) + μ.withDensity (weight v) := by
  rw [split μ hu hv, split ν hu hv, weighted_support μ hu hv, weighted_support ν hu hv,
    heq, add_right_comm]

theorem unweight (μ : Measure X) (hu : Measurable u) (hv : Measurable v) (hnt : ∀ x, u x ≠ ⊤) :
    (μ.withDensity (gap u v)).withDensity (gap u v)⁻¹ = μ.restrict {x | v x < u x} := by
  rw [← withDensity_mul _ (measurable_gap hu hv) (measurable_gap hu hv).inv]
  have he : (gap u v) * (gap u v)⁻¹ = {x | v x < u x}.indicator 1 := by
    ext x
    simp only [Pi.mul_apply, Pi.inv_apply, gap, Pi.sub_apply, weight,
      Function.comp_apply, Pi.sup_apply]
    by_cases h : v x < u x
    · rw [indicator_of_mem h, sup_eq_left.mpr h.le, Pi.one_apply]
      exact ENNReal.mul_inv_cancel (tsub_pos_of_lt (increasing h)).ne'
        ((tsub_le_self).trans_lt (lt_top_iff_ne_top.mpr (finite (hnt x)))).ne
    · rw [indicator_of_notMem h, sup_eq_right.mpr (not_lt.mp h), tsub_self, zero_mul]
  rw [he, withDensity_indicator (measurableSet_lt hv hu), withDensity_one]

theorem cancel [SigmaFinite (μ.withDensity (weight v))] [SigmaFinite (ν.withDensity (weight v))]
    (hu : Measurable u) (hv : Measurable v) (hnt : ∀ x, u x ≠ ⊤)
    (h : μ.withDensity (weight (u ⊔ v)) + ν.withDensity (weight v) =
       ν.withDensity (weight (u ⊔ v)) + μ.withDensity (weight v)) :
    μ.restrict {x | v x < u x} = ν.restrict {x | v x < u x} := by
  rw [split μ hu hv, split ν hu hv, add_right_comm (ν.withDensity (gap u v)),
    Measure.add_left_inj, Measure.add_left_inj] at h
  rw [← unweight μ hu hv hnt, ← unweight ν hu hv hnt, h]

section OnPatch
variable [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem weighted_finite (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hu : UpperSemicontinuous u) (hn : ∀ x, u x ≠ ⊤) :
    IsFiniteMeasureOnCompacts (μ.withDensity (weight u)) := by
  constructor
  intro K hK
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x, _, hx⟩ := (hu.upperSemicontinuousOn K).exists_isMaxOn h hK
  rw [withDensity_apply _ hK.measurableSet]
  apply lt_of_le_of_lt (setLIntegral_mono (g := fun _ => weight u x)
    measurable_const (fun y hy => increasing.monotone (hx hy)))
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (finite (hn x))) hK.measure_lt_top

theorem radon_of_compact (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : Radon μ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem radon_add (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    Radon (μ+ν) := by
  let _ : IsFiniteMeasureOnCompacts (μ+ν) :=
    ⟨fun _ hK => ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  exact radon_of_compact _

theorem transfer {a b : ℕ → FieldOn X} {ρ σ : ℕ → Measure X}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hu : UpperSemicontinuous u) (hv : UpperSemicontinuous v)
    (hnu : ∀ x, u x ≠ ⊤) (hnv : ∀ x, v x ≠ ⊤)
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (h₁ : LocalWeak (fun j => (ρ j).withDensity (weight (a j ⊔ b j)))
      (μ.withDensity (weight (u ⊔ v))))
    (h₂ : LocalWeak (fun j => (σ j).withDensity (weight (b j)))
      (ν.withDensity (weight v)))
    (h₃ : LocalWeak (fun j => (σ j).withDensity (weight (a j ⊔ b j)))
      (ν.withDensity (weight (u ⊔ v))))
    (h₄ : LocalWeak (fun j => (ρ j).withDensity (weight (b j)))
      (μ.withDensity (weight v)))
    (hl : ∀ j, (ρ j).restrict {x | b j x < a j x} = (σ j).restrict {x | b j x < a j x}) :
    μ.restrict {x | v x < u x} = ν.restrict {x | v x < u x} := by
  have hnt (x : X) : (u ⊔ v) x ≠ ⊤ :=
    (max_lt (lt_top_iff_ne_top.mpr (hnu x)) (lt_top_iff_ne_top.mpr (hnv x))).ne
  let _ := weighted_finite μ hv hnv
  let _ := weighted_finite ν hv hnv
  let _ := weighted_finite μ (hu.sup hv) hnt
  let _ := weighted_finite ν (hu.sup hv) hnt
  have h := weak_add h₁ h₂
  simp_rw [fun j => cross_sum (ha j) (hb j) (hl j)] at h
  exact cancel hu.measurable hv.measurable hnu
    (h.unique (weak_add h₃ h₄) (radon_add _ _) (radon_add _ _))

end OnPatch

section Classical
variable {n k : ℕ} {D Ω : Set (Point n)}

theorem onto : Function.Surjective exponential := by
  intro y
  by_cases hy : y = ∞
  · exact ⟨⊤, hy.symm⟩
  by_cases hz : y = 0
  · exact ⟨⊥, hz.symm⟩
  refine ⟨↑(Real.log y.toReal), ?_⟩
  change ENNReal.ofReal (Real.exp (Real.log y.toReal)) = y
  rw [Real.exp_log (ENNReal.toReal_pos hz hy), ENNReal.ofReal_toReal hy]

def posExp (x : EReal) : EReal := (exponential x : EReal)

theorem continuous_posExp : Continuous posExp :=
  EReal.continuous_coe_ennreal_iff.mpr
    (increasing.orderIsoOfSurjective exponential onto).continuous

theorem strict_posExp : StrictMono posExp :=
  fun _ _ h => EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (increasing h)

theorem posExp_real (r : ℝ) : posExp (↑r) = (↑(Real.exp r) : EReal) := by
  change ((ENNReal.ofReal (Real.exp r) : ℝ≥0∞) : EReal) = _
  rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]

theorem posExp_bot : posExp ⊥ = 0 := EReal.coe_ennreal_zero

omit [MeasurableSpace X] in
theorem upper_posExp [TopologicalSpace X] (h : UpperSemicontinuous u) :
    UpperSemicontinuous (posExp ∘ u) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : 0 ≤ y
  · obtain ⟨r, hr⟩ := onto y.toENNReal
    have he : y = posExp r := by rw [posExp, hr, EReal.coe_toENNReal hy]
    have hs : (posExp ∘ u) ⁻¹' Iio y = u ⁻¹' Iio r := by
      rw [he]
      exact Set.ext fun _ => strict_posExp.lt_iff_lt
    rw [hs]
    exact upperSemicontinuous_iff_isOpen_preimage.mp h _
  · have hs : (posExp ∘ u) ⁻¹' Iio y = ∅ := by
      exact eq_empty_of_forall_notMem fun _ hlt =>
        hy (le_trans (EReal.coe_ennreal_nonneg _) (le_of_lt hlt))
    rw [hs]
    exact isOpen_empty

/-- A quadratic touching zero from above is nonnegative in every
direction after adding the two inequalities at opposite increments. -/
theorem zero_admissible (hD : IsOpen D) : Phi k (fun _ : D => 0) := by
  refine ⟨upperSemicontinuous_const, fun _ => EReal.zero_ne_top, ?_, ?_⟩
  · rintro U _ ⟨x, hx⟩
    exact ⟨x, hx, EReal.zero_ne_bot⟩
  rintro x c p A hA ⟨hc, h⟩
  have hc' : c = 0 := EReal.coe_eq_coe_iff.mp (hc.symm.trans EReal.coe_zero.symm)
  subst c
  have hl : ∀ᶠ y in 𝓝 x.val, 0 ≤ (∑ i, p i * (y i - x.val i)) +
      (∑ i, ∑ j, A i j * (y i - x.val i) * (y j - x.val j)) / 2 := by
    rw [← hD.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    filter_upwards [h] with y hy
    simpa only [zero_add, EReal.coe_nonneg] using hy
  have hp : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hA)
    intro b
    rw [star_trivial]
    have hd : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t * dotProduct p b +
        t ^ 2 * dotProduct b (A.mulVec b) / 2 := by
      have ht : Tendsto (fun t : ℝ => x.val + t • b) (𝓝 0) (𝓝 x.val) := by
        simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const b).const_add x.val
      filter_upwards [ht.eventually hl] with t ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at ht
      refine ht.trans_eq ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
    have hd' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 ≤ t ^ 2 * dotProduct b (A.mulVec b) := by
      filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds,
        (hn.eventually hd).filter_mono nhdsWithin_le_nhds] with t ht h1 h2
      exact ⟨ht, by linarith⟩
    obtain ⟨t, ht, hpos⟩ := hd'.exists
    exact nonneg_of_mul_nonneg_right hpos (sq_pos_of_pos ht)
  intro j _ _
  exact Finset.sum_nonneg fun S _ => (hp.submatrix (fun i : S => i.val)).det_nonneg

/-- The supporting line at each finite value only requires the affine
closure of the cone. At a pole use the zero function instead. -/
theorem admissible_exp {f : FieldOn D} (hf : Phi k f)
    (hzero : Phi k (fun _ : D => 0)) : Phi k (posExp ∘ f) := by
  refine ⟨upper_posExp hf.upper, ?_, ?_, ?_⟩
  · intro x
    exact (strict_posExp (lt_top_iff_ne_top.mpr (hf.noTop x))).ne
  · intro U _ hU
    obtain ⟨x, hx⟩ := hU
    exact ⟨x, hx, EReal.coe_ennreal_ne_bot _⟩
  · rintro x c p A hA ⟨hc, hlocal⟩
    change posExp (f x) = (↑c : EReal) at hc
    cases hx : f x using EReal.rec with
    | top => exact (hf.noTop x hx).elim
    | bot =>
      rw [hx, posExp_bot] at hc
      apply hzero.test x c p A hA
      refine ⟨hc, ?_⟩
      filter_upwards [hlocal] with y hy
      exact le_trans (EReal.coe_ennreal_nonneg _) hy
    | coe r =>
      rw [hx, posExp_real, EReal.coe_eq_coe_iff] at hc
      subst c
      apply (hf.positive_multiple (Real.exp_pos r)).test x (Real.exp r * r) p A hA
      constructor
      · dsimp only
        rw [hx, EReal.coe_mul]
      · filter_upwards [hlocal] with y hy
        simp only [Function.comp_apply] at hy
        cases hy' : f y using EReal.rec with
        | top => exact (hf.noTop y hy').elim
        | bot =>
          rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (Real.exp_pos r))]
          exact bot_le
        | coe t =>
          rw [hy', posExp_real, EReal.coe_le_coe_iff] at hy
          rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
          have h := Real.add_one_le_exp (t-r)
          rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos r)] at h
          linarith

/-- A decreasing continuous admissible sequence on an interior domain. -/
structure Decreases (k : ℕ) (a : ℕ → FieldOn D) (u : FieldOn D) : Prop where
  admissible : ∀ i, Phi k (a i)
  cont : ∀ i, Continuous (a i)
  finite : ∀ i x, a i x ≠ ⊥
  mono : Antitone a
  limit : ∀ x, Tendsto (fun i => a i x) atTop (𝓝 (u x))

theorem Decreases.maximum {a b : ℕ → FieldOn D} {f g : FieldOn D}
    (ha : Decreases k a f) (hb : Decreases k b g) :
    Decreases k (fun i => a i ⊔ b i) (f ⊔ g) :=
  ⟨fun i => (ha.admissible i).maximum (hb.admissible i),
   fun i => (ha.cont i).sup (hb.cont i),
     fun i x => (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (ha.finite i x)) le_sup_left).ne',
     ha.mono.sup hb.mono,
   fun x => (ha.limit x).max (hb.limit x)⟩

/-- Diagonal specialization of Trudinger–Wang III, Theorem 2.6, to
weights exp(f) for a decreasing approximation of f. The other k
entries coincide. The boundedness required of exp(f) on compact
subsets is automatic for upper semicontinuous f with no value +∞. -/
def ExponentialTW3 (k : ℕ) (N : FieldOn D → Measure D) : Prop :=
  ∀ {a b : ℕ → FieldOn D} {f g : FieldOn D}, Phi k f → Phi k g →
    Decreases k a f → Decreases k b g →
    LocalWeak (fun i => (N (b i)).withDensity (weight (a i))) ((N g).withDensity (weight f))

/-- Diagonal nonnegative-weight case of [47, Theorem 2.6]. The Hessian
entries coincide. Restriction to continuous approximants and all
pointwise values bounded on each compact set suffices here. -/
def TW3 (k : ℕ) (N : FieldOn D → Measure D) : Prop :=
  ∀ {a b : ℕ → FieldOn D} {f g : FieldOn D}, Phi k f → Phi k g →
    Decreases k a f → Decreases k b g →
    (∀ x, 0 ≤ f x) → (∀ K : Set D, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal)) →
    LocalWeak (fun i => (N (b i)).withDensity (fun x => (a i x).toENNReal))
      ((N g).withDensity (fun x => (f x).toENNReal))

theorem specialize {N : FieldOn D → Measure D} (hzero : Phi k (fun _ : D => 0))
    (tw : TW3 k N) : ExponentialTW3 k N := by
  intro a b f g hf hg ha hb
  have he := admissible_exp hf hzero
  have hseq : Decreases k (fun i => posExp ∘ a i) (posExp ∘ f) :=
    ⟨fun i => admissible_exp (ha.admissible i) hzero,
     fun i => continuous_posExp.comp (ha.cont i),
     fun _ _ => EReal.coe_ennreal_ne_bot _,
     fun _ _ h x => strict_posExp.monotone (ha.mono h x),
     fun x => (continuous_posExp.tendsto _).comp (ha.limit x)⟩
  have hlim := tw he hg hseq hb (fun x => EReal.coe_ennreal_nonneg _) (by
    intro K hK
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨0, fun _ hx => (h ▸ hx : _ ∈ (∅ : Set D)).elim⟩
    obtain ⟨y, _, hy⟩ := (he.upper.upperSemicontinuousOn K).exists_isMaxOn h hK
    refine ⟨((posExp ∘ f) y).toReal, fun x hx => ?_⟩
    rw [EReal.coe_toReal (he.noTop y) (EReal.coe_ennreal_ne_bot _)]
    exact hy hx)
  simpa only [weight, Function.comp_def, posExp, EReal.toENNReal_coe] using hlim

/-- Locality on open sets for continuous functions only. -/
def OpenLocal (k : ℕ) (N : FieldOn D → Measure D) : Prop :=
  ∀ {f g : FieldOn D}, Phi k f → Phi k g → Continuous f → Continuous g →
    ∀ S : Set D, IsOpen S → EqOn f g S → (N f).restrict S = (N g).restrict S

theorem branch_on_patch (hD : IsOpen D) {N : FieldOn D → Measure D}
    (reg : ∀ {f}, Phi k f → Radon (N f)) (loc : OpenLocal k N)
    (tw : ExponentialTW3 k N) {f g : FieldOn D}
    (hf : Phi k f) (hg : Phi k g) {a b : ℕ → FieldOn D}
    (ha : Decreases k a f) (hb : Decreases k b g) :
    BranchLocality N f g := by
  let _ := hD.locallyCompactSpace
  let _ := (reg hf).1
  let _ := (reg (hf.maximum hg)).1
  have hw := hf.maximum hg
  have hc := ha.maximum hb
  have hloc (i : ℕ) :
      (N (a i ⊔ b i)).restrict {x | b i x < a i x} =
      (N (a i)).restrict {x | b i x < a i x} :=
    loc (hc.admissible i) (ha.admissible i) (hc.cont i) (ha.cont i) _
      (isOpen_lt (hb.cont i) (ha.cont i)) (fun _ hx => sup_eq_left.mpr (le_of_lt hx))
  have hid := transfer hf.upper hg.upper hf.noTop hg.noTop
    (fun i => (ha.cont i).measurable) (fun i => (hb.cont i).measurable)
    (tw hw hw hc hc) (tw hg hf hb ha) (tw hw hf hc ha) (tw hg hw hb hc) hloc
  intro E hE he
  have h := congrArg (fun m : Measure D => m E) hid
  simpa only [Measure.restrict_apply hE, inter_eq_self_of_subset_left he] using h

/-- The classical facts are required on an open neighborhood of each
compact set. In particular this does not assume global continuous
decreasing approximation on an arbitrary open domain. -/
structure Background (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  regular : ∀ {f}, Phi k f → Radon (M f)
  neighborhoods : ∀ K : Set Ω, IsCompact K →
    ∃ (D : Set (Point n)) (h : D ⊆ Ω) (N : FieldOn D → Measure D),
      IsOpen D ∧ K ⊆ range (inclusion h) ∧
      (∀ {f}, Phi k f → Radon (N f)) ∧ OpenLocal k N ∧ TW3 k N ∧
      ∀ f, Phi k f →
        Phi k (f ∘ inclusion h) ∧ N (f ∘ inclusion h) = Measure.comap (inclusion h) (M f) ∧
        ∃ a, Decreases k a (f ∘ inclusion h)

/-- Strict branch locality on the original domain. -/
theorem branch {M : FieldOn Ω → Measure Ω} {f g : FieldOn Ω}
    (bg : Background k Ω M) (hf : Phi k f) (hg : Phi k g) : BranchLocality M f g := by
  let _ := (bg.regular hf).2.1
  let _ := (bg.regular (hf.maximum hg)).2.1
  intro S hS hs
  rw [hS.measure_eq_iSup_isCompact (M (f ⊔ g)), hS.measure_eq_iSup_isCompact (M f)]
  refine iSup_congr fun K => iSup_congr fun hKS => iSup_congr fun hK => ?_
  obtain ⟨D, h, N, hD, hcover, reg, loc, tw, hrest⟩ := bg.neighborhoods K hK
  obtain ⟨hu, eu, a, ha⟩ := hrest f hf
  obtain ⟨hv, _, b, hb⟩ := hrest g hg
  have he := (hrest (f ⊔ g) (hf.maximum hg)).2.1
  have hm := (Topology.IsOpenEmbedding.inclusion h
    (hD.preimage (continuous_subtype_val (p := fun x => x ∈ Ω)))).measurableEmbedding
  have hk := branch_on_patch hD reg loc (specialize (zero_admissible hD) tw) hu hv ha hb (inclusion h ⁻¹' K)
    (hK.measurableSet.preimage hm.measurable) (fun _ hx => hs (hKS hx))
  change N ((f ⊔ g) ∘ inclusion h) (inclusion h ⁻¹' K) = _ at hk
  rw [he, eu, hm.comap_apply, hm.comap_apply, image_preimage_eq_of_subset hcover] at hk
  exact hk

end Classical

section OffPoles

private theorem coe_sup (r s : ℝ) : ((r : EReal) ⊔ (s : EReal)).toReal = max r s := by
  rcases le_total r s with h|h
  · rw [sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h), max_eq_right h, EReal.toReal_coe]
  · rw [sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h), max_eq_left h, EReal.toReal_coe]

theorem shift_bound (r s : EReal) (hr : r ≠ ⊤) (hs : s ≠ ⊤)
    (hr' : r ≠ ⊥) (hs' : s ≠ ⊥) (i : ℕ) :
    |(r ⊔ (s + ↑(-stepSize i))).toReal - (r ⊔ s).toReal| ≤ stepSize i := by
  rw [← EReal.coe_toReal hr hr', ← EReal.coe_toReal hs hs', ← EReal.coe_add, coe_sup, coe_sup]
  have h := stepSize_pos i
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    rcases le_total r.toReal s.toReal with x|x
    · rw [max_eq_right x, add_comm]
      exact le_max_right _ _
    · rw [max_eq_left x]
      exact (add_le_of_nonpos_left (neg_nonpos.mpr h.le)).trans (le_max_left _ _)
  · exact (sub_nonpos.mpr
      (max_le_max le_rfl (add_le_of_nonpos_right (neg_nonpos.mpr h.le)))).trans h.le

theorem approximate_shift [TopologicalSpace X] (V : Measure X) [IsFiniteMeasureOnCompacts V]
    (hut : ∀ x, u x ≠ ⊤) (hvt : ∀ x, v x ≠ ⊤)
    (hub : ∀ᵐ x ∂V, u x ≠ ⊥) (hvb : ∀ᵐ x ∂V, v x ≠ ⊥) :
    LocalL1 V (fun i => u ⊔ shifted v i) (u ⊔ v) := by
  intro K hK
  have hst : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ENNReal.Tendsto.mul_const (b := V K) (ENNReal.tendsto_ofReal hst)
    (.inr hK.measure_lt_top.ne)
  rw [ENNReal.ofReal_zero, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => ?_)
  change _ ≤ ENNReal.ofReal (stepSize i) * V K
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hub, ae_restrict_of_ae hvb] with x h₁ h₂
  exact ENNReal.ofReal_le_ofReal (shift_bound (u x) (v x) (hut x) (hvt x) h₁ h₂ i)

variable [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {A : FieldOn X → Prop} {M : FieldOn X → Measure X} {V : Measure X}

/-- Translation invariance, local weak continuity and the background
properties of admissible fields on a general ambient space. -/
structure Rules (A : FieldOn X → Prop) (M : FieldOn X → Measure X) (V : Measure X) : Prop where
  upper : ∀ {f}, A f → UpperSemicontinuous f
  noTop : ∀ {f}, A f → ∀ x, f x ≠ ⊤
  finite : ∀ {f}, A f → ∀ᵐ x ∂V, f x ≠ ⊥
  regular : ∀ {f}, A f → IsFiniteMeasureOnCompacts (M f)
  max : ∀ {f g}, A f → A g → A (f ⊔ g)
  shift : ∀ {f}, A f → ∀ i, A (shifted f i) ∧ M (shifted f i) = M f
  continuity : ∀ {a : ℕ → FieldOn X} {f}, (∀ i, A (a i)) → A f →
    LocalL1 V a f → UpperOnCompacts (fun i => M (a i)) (M f)

omit [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] in
private theorem restrict_le (hu : Measurable u) (hv : Measurable v)
    (loc : BranchLocality M u v) :
    (M u).restrict {x | v x < u x} ≤ M (u ⊔ v) := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.restrict_apply hE, ← loc _ (hE.inter (measurableSet_lt hv hu)) inter_subset_right]
  exact measure_mono inter_subset_left

theorem off_poles [IsFiniteMeasureOnCompacts V] (bg : Rules A M V)
    (loc : ∀ {f g}, A f → A g → BranchLocality M f g)
    (hu : A u) (hv : A v) (h₁ : ν ≤ M u) (h₂ : ν ≤ M v) :
    ν.restrict (poles u v)ᶜ ≤ M (u ⊔ v) := by
  let _ := bg.regular hu
  let _ : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hK => (Measure.le_iff'.mp h₁ _).trans_lt hK.measure_lt_top⟩
  have hsat := approximate_shift V (bg.noTop hu) (bg.noTop hv) (bg.finite hu) (bg.finite hv)
  have hcont := bg.continuity (fun i => bg.max hu (bg.shift hv i).1) (bg.max hu hv) hsat
  apply finite_ties (bg.upper hu).measurable (bg.upper hv).measurable
    (bg.noTop hu) (bg.noTop hv) hcont
  · intro i
    exact (Measure.restrict_mono_measure h₁ _).trans (restrict_le (bg.upper hu).measurable
      (bg.upper (bg.shift hv i).1).measurable (loc hu (bg.shift hv i).1))
  · intro i
    have h := restrict_le (bg.upper (bg.shift hv i).1).measurable (bg.upper hu).measurable
      (loc (bg.shift hv i).1 hu)
    rw [(bg.shift hv i).2, sup_comm] at h
    exact (Measure.restrict_mono_measure h₂ _).trans h

/-- The locality hypothesis of `Rescaling.BoundedTheory` for a pair of
real representatives. The pole set is formed before passing to representatives. -/
theorem off_poles_real [IsFiniteMeasureOnCompacts V] (bg : Rules A M V)
    (loc : ∀ {f g}, A f → A g → BranchLocality M f g)
    (smul : ∀ {f}, A f → ∀ t : ℝ, 0 < t → A (fun x => (t:EReal) * f x))
    {H : (X → ℝ) → Measure X}
    (represent : ∀ {a : FieldOn X} {b : X → ℝ}, A a →
       (∀ᵐ x ∂V, a x = (↑(b x) : EReal)) → H b = M a)
    (hu : A u) (hv : A v) {w z : X → ℝ}
    (hw : ∀ᵐ x ∂V, u x = (↑(w x) : EReal)) (hz : ∀ᵐ x ∂V, v x = (↑(z x) : EReal)) :
    ∀ t : ℝ, 0 < t → ∀ ρ : Measure X, ρ ≤ H w → ρ ≤ H (fun x => t * z x) →
      ρ.restrict (poles u v)ᶜ ≤ H (fun x => max (w x) (t * z x)) := by
  intro t ht ρ h₁ h₂
  let b : FieldOn X := fun x => (t:EReal) * v x
  have hb : A b := smul hv t ht
  have he : ∀ᵐ x ∂V, b x = (↑(t * z x) : EReal) := by
    filter_upwards [hz] with x hx
    simp only [b, hx, EReal.coe_mul]
  have hf : ∀ᵐ x ∂V, (u ⊔ b) x = (↑(max (w x) (t * z x)) : EReal) := by
    filter_upwards [hw, he] with x h₃ h₄
    rw [Pi.sup_apply, h₃, h₄]
    rcases le_total (w x) (t*z x) with hx|hx
    · rw [sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr hx), max_eq_right hx]
    · rw [sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr hx), max_eq_left hx]
  have hp : poles u b = poles u v := by
    ext x
    have ht' := EReal.coe_pos.mpr ht
    simp [poles, b, EReal.mul_eq_bot, ht', ht'.not_gt]
  rw [represent hu hw] at h₁
  rw [represent hb he] at h₂
  rw [represent (bg.max hu hb) hf, ← hp]
  exact off_poles bg loc hu hb h₁ h₂

end OffPoles

section Calculus
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

theorem add_constant {u : FieldOn Ω} (hu : Phi k u) (d : ℝ) :
    Phi k (fun x => u x + ↑d) := by
  refine ⟨?_, fun x => EReal.add_ne_top (hu.noTop x) (EReal.coe_ne_top d), ?_, ?_⟩
  · rw [upperSemicontinuous_iff_isOpen_preimage]
    intro t
    have he : (fun x => u x + ↑d) ⁻¹' Iio t = u ⁻¹' Iio (t - ↑d) :=
      Set.ext fun _ => (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot d))
        (.inl (EReal.coe_ne_top d))).symm
    rw [he]
    exact upperSemicontinuous_iff_isOpen_preimage.mp hu.upper _
  · intro U ho hn
    obtain ⟨x, hx, hf⟩ := hu.proper U ho hn
    exact ⟨x, hx, fun h => (EReal.add_eq_bot_iff.mp h).elim hf (EReal.coe_ne_bot d)⟩
  · rintro x c p A hA ⟨hc, hl⟩
    apply hu.test x (c - d) p A hA
    constructor
    · change u x + ↑d = ↑c at hc
      rw [EReal.coe_sub, ← hc, EReal.add_sub_cancel_right]
    · filter_upwards [hl] with y hy
      rw [sub_add_eq_add_sub, sub_add_eq_add_sub, EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot d))
        (.inl (EReal.coe_ne_top d))).mpr hy

theorem hessian_shift (f : Point n → ℝ) (d : ℝ) (x : Point n) :
    hessian (fun y => f y + d) x = hessian f x := by
  have he : fderiv ℝ (fun y => f y + d) = fderiv ℝ f :=
    funext fun _ => fderiv_add_const d
  rw [hessian, he, hessian]

theorem approximates_shift {u : FieldOn Ω} {a : ℕ → Point n → ℝ}
    (hu : Phi k u) (hf : ∀ᵐ x ∂dx Ω, u x ≠ ⊥) (ha : Approximates k u a) (d : ℝ) :
    Approximates k (fun x => u x + ↑d) (fun i y => a i y + d) := by
  constructor
  · intro K hK
    apply Tendsto.congr' _ (ha.1 K hK)
    refine Eventually.of_forall fun i => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf] with x hx
    simp only [EReal.toReal_add (hu.noTop x) hx (EReal.coe_ne_top d) (EReal.coe_ne_bot d),
      EReal.toReal_coe, add_sub_add_right_eq_sub]
  · intro K hK
    filter_upwards [ha.2 K hK] with i hi
    intro x hx
    rw [hessian_shift]
    exact ⟨(hi x hx).1.add contDiffAt_const, (hi x hx).2⟩

/-- Translation invariance follows from the smooth graph and uniqueness
of the weak limit. -/
theorem translation (hΩ : IsOpen Ω)
    (graph : ∀ {u}, Phi k u → HasHessian k u (M u)) {u : FieldOn Ω}
    (hu : Phi k u) (d : ℝ) : M (fun x => u x + ↑d) = M u := by
  let _ := hΩ.locallyCompactSpace
  have hv := graph (add_constant hu d)
  obtain ⟨a, ha⟩ := (graph hu).approx
  have h := hv.weak _ (approximates_shift hu (graph hu).finiteAE ha d)
  have he (i : ℕ) : smoothMeasure k Ω (fun y => a i y + d) = smoothMeasure k Ω (a i) := by
    simp only [smoothMeasure, F, hessian_shift]
  simp_rw [he] at h
  exact h.unique ((graph hu).weak _ ha) hv.radon (graph hu).radon

theorem finite_dx (hΩ : IsOpen Ω) : IsFiniteMeasureOnCompacts (dx Ω) := by
  constructor
  intro K hK
  rw [dx, (MeasurableEmbedding.subtype_coe hΩ.measurableSet).comap_apply]
  exact (hK.image continuous_subtype_val).measure_lt_top

/-- The two locality inputs and the shift law in the Dirichlet calculus
are consequences of the preceding lemmas. -/
theorem calculus (bg : Background k Ω M) (hΩ : IsOpen Ω)
    (graph : ∀ {u}, Phi k u → HasHessian k u (M u))
    (continuity : ∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
      LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u))
    (reps : ∀ {u v}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v)
    (addTest : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
      ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
      M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z))
    (balance : ∀ {u v}, Phi k u → Phi k v → ∀ K, IsCompact K →
      (∀ x ∉ K, u x = v x) → M u K = M v K) : Calculus k Ω M := by
  let _ := finite_dx hΩ
  refine ⟨graph, continuity, reps, ?_, ?_, branch bg, addTest, balance⟩
  · intro u hu i
    exact ⟨add_constant hu _, translation hΩ graph hu _⟩
  · intro u v hu hv
    exact approximate_shift (dx Ω) hu.noTop hv.noTop (graph hu).finiteAE (graph hv).finiteAE

end Calculus
end Hessian.Locality
