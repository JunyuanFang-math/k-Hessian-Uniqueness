import Hessian.EstCutoff
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! A local Poincaré estimate by translating a compact patch along short segments. -/

open MeasureTheory Filter Set Metric
open scoped ENNReal
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W B : Set (Space n)} {u : FieldFn n}

private theorem translated_le {f : FieldFn n} (hf : IntegrableOn f U volume)
    (hn : ∀ x, 0 ≤ f x) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (z : Space n) (hz : ∀ x ∈ V, x + z ∈ U) :
    (∫ x in V, f (x + z)) ≤ ∫ x in U, f x := by
  have hi : Integrable (fun x => U.indicator f (x+z)) :=
    (hf.integrable_indicator hU).comp_add_right z
  calc
    _ = ∫ x in V, U.indicator f (x+z) := by
      exact setIntegral_congr_fun hV fun x hx => (indicator_of_mem (hz x hx) f).symm
    _ ≤ ∫ x, U.indicator f (x+z) :=
      setIntegral_le_integral hi (Eventually.of_forall fun x => indicator_nonneg
        (fun x _ => hn x) (x+z))
    _ = _ := by rw [integral_add_right_eq_self, integral_indicator hU]

private theorem average_power {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (h₀ : μ S ≠ 0) (h₁ : μ S ≠ ∞)
    {f : α → ℝ} (hf : IntegrableOn f S μ) (hn : ∀ a, 0 ≤ f a)
    (hp : IntegrableOn (fun a => f a ^ k) S μ) :
    ((μ.real S)⁻¹ * ∫ a in S, f a ∂μ) ^ k ≤ (μ.real S)⁻¹ * ∫ a in S, f a ^ k ∂μ := by
  simpa only [setAverage_eq, smul_eq_mul] using
    (convexOn_pow k).map_set_average_le (continuousOn_pow k) isClosed_Ici h₀ h₁
      (Eventually.of_forall fun a => hn a) hf hp

/-- Short translations are controlled by the integral of the gradient on the segment. -/
private theorem segment_power (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (k : ℕ) {x z : Space n} (hz : ‖z‖ ≤ 1)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) :
    |u (x + z) - u x|^k ≤ ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ u (x+t • z)‖^k := by
  let g := fun t : ℝ => fderiv ℝ u (x+t • z)
  have hg : ContinuousOn g (Icc (0:ℝ) 1) :=
    (hu.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => hin t ht)
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => u (x+r • z)) (g t z) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h : HasDerivAt (fun r : ℝ => x+r • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    exact ((hu.contDiffAt (hU.mem_nhds (hin t ht))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t h
  have hclm := hg.clm_apply (continuousOn_const (c := z))
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hclm.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    one_smul, zero_smul, add_zero] at hft
  have hgi : IntegrableOn (fun t => ‖g t‖) (Icc (0:ℝ) 1) volume :=
    hg.norm.integrableOn_compact isCompact_Icc
  have hle : |u (x + z) - u x| ≤ ∫ t in Icc (0:ℝ) 1, ‖g t‖ := by
    rw [← hft, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (hclm.norm.integrableOn_compact isCompact_Icc) hgi ?_)
    intro t
    exact ((g t).le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  refine (pow_le_pow_left₀ (abs_nonneg _) hle k).trans ?_
  have hp : IntegrableOn (fun t => ‖g t‖^k) (Icc (0:ℝ) 1) volume :=
    (hg.norm.pow k).integrableOn_compact isCompact_Icc
  simpa [Measure.real, g] using average_power (by simp) (by simp) hgi
    (fun t => norm_nonneg _) hp

private theorem translation_power (hU : IsOpen U) (hV : Interior V U)
    (hW : Interior W U) (hu : ContDiffOn ℝ 2 u U) (k : ℕ)
    {z : Space n} (hz : ‖z‖ ≤ 1)
    (hin : ∀ x ∈ closure V, ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ W) :
    (∫ x in V, |u (x+z) - u x|^k) ≤ gradMass 0 k W u := by
  let S := Icc (0:ℝ) 1
  let g := fun y => ‖fderiv ℝ u y‖ ^ k
  let G := fun x (t : ℝ) => g (x+t • z)
  have hg : ContinuousOn g U :=
    (hu.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm.pow k
  have hG : ContinuousOn (Function.uncurry G) (closure V ×ˢ S) :=
    hg.comp (continuous_fst.add (continuous_snd.smul continuous_const)).continuousOn
      (fun p hp => hW.sub (hin _ hp.1 _ hp.2))
  have hgi : Integrable (Function.uncurry G)
      ((volume.restrict V).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact (hG.integrableOn_compact (hV.compact.prod isCompact_Icc)).mono_set
      (Set.prod_mono subset_closure Subset.rfl)
  have hcont : ContinuousOn (fun x => |u (x+z) - u x|^k) (closure V) := by
    refine ((hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      ?_).sub (hu.continuousOn.mono hV.inside)).abs.pow k
    intro x hx
    simpa using hW.sub (hin x hx 1 (right_mem_Icc.mpr zero_le_one))
  have hi : IntegrableOn (fun x => |u (x+z) - u x|^k) V volume :=
    (hcont.integrableOn_compact hV.compact).mono_set subset_closure
  calc
    _ ≤ ∫ x in V, ∫ t in S, G x t := by
      apply setIntegral_mono_on hi hgi.integral_prod_left hV.isOpen.measurableSet
      exact fun x hx => segment_power hU hu k hz
        (fun t ht => hW.sub (hin x (subset_closure hx) t ht))
    _ = ∫ t in S, ∫ x in V, G x t := integral_integral_swap hgi
    _ ≤ ∫ _t in S, ∫ y in W, g y := by
      apply setIntegral_mono_on hgi.integral_prod_right
        (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
      exact fun t ht => translated_le (hW.int hg) (fun _ => by unfold g; positivity)
        hW.isOpen.measurableSet hV.isOpen.measurableSet (t • z)
        (fun x hx => hin x (subset_closure hx) t ht)
    _ = _ := by simp [gradMass, F, minors, S, g, Measure.real]

private theorem power_split {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ b + c) (k : ℕ) :
    a ^ k ≤ 2^k * (b^k + c^k) := by
  rcases le_total b c with h'|h'
  · refine (pow_le_pow_left₀ ha (show a ≤ 2*c by linarith) k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hb k)) (by positivity)
  · refine (pow_le_pow_left₀ ha (show a ≤ 2*b by linarith) k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hc k)) (by positivity)

private theorem average_translation (hU : IsOpen U) (hu : Input k U u)
    (hB : IsCompact B) (hb : volume B ≠ 0)
    (x : Space n) (hin : ∀ z ∈ B, x+z ∈ U) :
    |u x| ^ k ≤ 2^k * (((volume.real B)⁻¹ * size U u)^k +
      (volume.real B)⁻¹ * ∫ z in B, |u (x+z) - u x|^k) := by
  let h := fun z => |u (x+z)|
  let d := fun z => |u (x+z) - u x|
  have hc : ContinuousOn (fun z => u (x+z)) B :=
    hu.smooth.1.continuousOn.comp (continuous_const.add continuous_id).continuousOn hin
  have hi : IntegrableOn h B volume := hc.abs.integrableOn_compact hB
  have hd : ContinuousOn d B := (hc.sub continuousOn_const).abs
  have hdi : IntegrableOn d B volume := hd.integrableOn_compact hB
  have hs : (∫ z in B, h z) ≤ size U u := by
    have htr := translated_le hu.finite.abs (fun _ => abs_nonneg _) hU.measurableSet
      hB.measurableSet x (fun z hz => by rw [add_comm]; exact hin z hz)
    simpa only [h, size, add_comm x] using htr
  have hp := hB.measure_lt_top (μ := volume)
  have hle : |u x| ≤ (volume.real B)⁻¹ * size U u + (volume.real B)⁻¹ * ∫ z in B, d z := by
    calc
      _ = ⨍ _z in B, |u x| := (setAverage_const hb hp.ne _).symm
      _ ≤ ⨍ z in B, h z + d z := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply integral_mono (integrableOn_const hp.ne) (hi.add hdi)
        intro z
        change |u x| ≤ |u (x+z)| + |u (x+z)-u x|
        simpa only [sub_sub_cancel] using abs_sub (u (x+z)) (u (x+z)-u x)
      _ ≤ _ := by
        rw [setAverage_eq, smul_eq_mul, integral_add hi hdi, mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _
  have hj := average_power hb hp.ne hdi (fun _ => abs_nonneg _) ((hd.pow k).integrableOn_compact hB)
  refine (power_split (abs_nonneg _) (mul_nonneg (by positivity) (size_nonneg _ _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)) hle k).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right hj _) (by positivity)

private theorem power_window (hU : IsOpen U) (hV : Interior V U)
    (hW : Interior W U) (hu : Input k U u) (hB : IsCompact B)
    (hb : volume B ≠ 0) (hz : ∀ z ∈ B, ‖z‖ ≤ 1)
    (hin : ∀ z ∈ B, ∀ x ∈ closure V, ∀ t ∈ Icc (0:ℝ) 1, x+t • z ∈ W) :
    energy 0 k V u ≤ 2^k * (volume.real V * (volume.real B)⁻¹ ^ k * size U u ^ k +
      gradMass 0 k W u) := by
  let G := fun x z => |u (x+z) - u x|^k
  have hi (x) (hx : x ∈ closure V) (z) (h : z ∈ B) : x + z ∈ U := by
    simpa using hW.sub (hin z h x hx 1 (right_mem_Icc.mpr zero_le_one))
  have hG : ContinuousOn (Function.uncurry G) (closure V ×ˢ B) := by
    have hc := hu.smooth.1.continuousOn
    have h₁ : MapsTo (fun p : Space n × Space n => p.1 + p.2) (closure V ×ˢ B) U :=
      fun p hp => hi _ hp.1 _ hp.2
    have h₂ : MapsTo Prod.fst (closure V ×ˢ B) U := fun p hp => hV.inside hp.1
    exact ((hc.comp (continuous_fst.add continuous_snd).continuousOn h₁).sub
      (hc.comp continuous_fst.continuousOn h₂)).abs.pow k
  have hgi : Integrable (Function.uncurry G)
      ((volume.restrict V).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hG.integrableOn_compact (hV.compact.prod hB)).mono_set
      (Set.prod_mono subset_closure Subset.rfl)
  have hsum : (∫ x in V, ∫ z in B, G x z) ≤ volume.real B * gradMass 0 k W u := by
    rw [integral_integral_swap hgi]
    refine le_trans ?_ (show (∫ _z in B, gradMass 0 k W u) = _ from
      by rw [setIntegral_const,smul_eq_mul]).le
    apply setIntegral_mono_on hgi.integral_prod_right
      (integrableOn_const hB.measure_lt_top.ne) hB.measurableSet
    exact fun z h => translation_power hU hV hW hu.smooth.1 k (hz z h) (hin z h)
  let c := ((volume.real B)⁻¹ * size U u)^k
  have hvc : IntegrableOn (fun _ => c) V volume :=
    integrableOn_const (ne_top_of_le_ne_top hV.compact.measure_lt_top.ne
      (measure_mono subset_closure))
  have hBpos : volume.real B ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hb,hB.measure_lt_top.ne⟩
  calc
    _ = ∫ x in V, |u x| ^ k := by simp [energy, F, minors]
    _ ≤ ∫ x in V, 2^k * (c + (volume.real B)⁻¹ * ∫ z in B, G x z) := by
      apply setIntegral_mono_on (hV.int (hu.smooth.1.continuousOn.abs.pow k))
        ((hvc.add (hgi.integral_prod_left.const_mul _)).const_mul _) hV.isOpen.measurableSet
      exact fun x hx => average_translation hU hu hB hb x (hi x (subset_closure hx))
    _ ≤ _ := by
      have hi' : IntegrableOn (fun x => ∫ z in B, G x z) V volume := hgi.integral_prod_left
      rw [integral_const_mul, integral_add hvc (hi'.const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold c
      rw [mul_pow, ← mul_assoc]
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (volume.real B)⁻¹)).trans_eq
        (inv_mul_cancel_left₀ hBpos _)

/-- A single interior enlargement suffices for every natural power. -/
theorem energy_poincare_all (k : ℕ) (U V : Set (Space n)) (hU : IsOpen U)
    (hV : Interior V U) :
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      energy 0 k V u ≤ D * (size U u ^ k + gradMass 0 k W u) := by
  obtain ⟨W,hW,hVW⟩ := inside_window hU hV.compact hV.inside
  obtain ⟨δ,hδ,ht⟩ := hV.compact.exists_thickening_subset_open hW.isOpen hVW
  let r := min (δ/2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  let B := closedBall (0 : Space n) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hb : volume B ≠ 0 := (measure_closedBall_pos volume _ hr).ne'
  have hnorm (z : Space n) (hz : z ∈ B) : ‖z‖ ≤ r := by
    simpa [B, mem_closedBall] using hz
  have hin (z) (hz : z ∈ B) (x) (hx : x ∈ closure V) (t) (ht' : t ∈ Icc (0:ℝ) 1) :
      x+t • z ∈ W := by
    apply ht
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt
      ((hnorm z hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  let a := volume.real V * (volume.real B)⁻¹ ^ k
  refine ⟨W,2^k * (a+1), hW, by unfold a; positivity, fun u hu => ?_⟩
  refine (power_window hU hV hW hu hB hb
    (fun z hz => (hnorm z hz).trans (min_le_right _ _)) hin).trans ?_
  rw [mul_assoc _ (a+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : 0 ≤ a := by unfold a; positivity
  change a * size U u ^ k + _ ≤ _
  linarith only [mul_nonneg ha (grad_nonneg k W u), pow_nonneg (size_nonneg U u) k]

theorem energy_poincare (_hk : 2 ≤ k) (U V : Set (Space n)) (hU : IsOpen U)
    (hV : Interior V U) :
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      energy 0 k V u ≤ D * (size U u ^ k + gradMass 0 k W u) :=
  energy_poincare_all k U V hU hV

end TW2
