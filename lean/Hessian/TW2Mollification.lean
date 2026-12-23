import Hessian.TW2Distribution
import Hessian.TW2Approximation

/-! # Mollification (2.10), Lemma 2.3, and the regularizer for Lemma 2.4 -/
noncomputable section
open Filter Set MeasureTheory Topology Metric
open scoped ContDiff Distributions Convolution
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {V : Set (Space n)} {δ : ℝ} {u : Space n → EReal}

structure Kernel (n : ℕ) where
  ρ : Space n → ℝ
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ x, 0 ≤ ρ x
  vanish : ∀ x, 1 ≤ ‖x‖ → ρ x = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y
  mass : ∫ x, ρ x = 1

def Kernel.scaled (p : Kernel n) (r : ℝ) (x : Space n) : ℝ :=
  (r ^ n)⁻¹ * p.ρ (r⁻¹ • x)

def moll (p : Kernel n) (u : Space n → EReal) (r : ℝ) :=
  convolution (fun y => (u y).toReal) (p.scaled r) (ContinuousLinearMap.mul ℝ ℝ) volume

variable {p : Kernel n} {r : ℝ}

lemma Kernel.scaled_smooth (p : Kernel n) (r : ℝ) : ContDiff ℝ ∞ (p.scaled r) :=
  contDiff_const.mul (p.smooth.comp (contDiff_id.const_smul (r⁻¹)))

lemma Kernel.away (p : Kernel n) (hr : 0 < r) {x : Space n} (hx : r ≤ ‖x‖) :
    p.scaled r x = 0 := by
  unfold scaled
  rw [p.vanish, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
  exact (one_le_div hr).mpr hx

lemma Kernel.compact (p : Kernel n) (hr : 0 < r) : HasCompactSupport (p.scaled r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (p.away hr h.le)

def Margin (Ω : Domain n) (V : Set (Space n)) (δ : ℝ) :=
  0 < δ ∧ ∀ x ∈ V, closedBall x δ ⊆ (Ω : Set (Space n))

/-- Smoothness needs only local L¹. Cut off separately around each centre. -/
theorem moll_smooth (p : Kernel n) (hm : Margin Ω V δ)
    (hi : LocallyIntegrableOn (fun x => (u x).toReal) Ω volume) (hr : r ∈ Ioo 0 δ) :
    ContDiffOn ℝ ∞ (moll p u r) V := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  have hk := isCompact_closedBall x δ
  have hloc := ((hi.integrableOn_compact_subset (hm.2 x hx) hk).integrable_indicator
    hk.measurableSet).locallyIntegrable
  have hc := (p.compact hr.1).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (n := ⊤) hloc (p.scaled_smooth r)
  refine ⟨ball x (δ-r), isOpen_ball, mem_ball_self (sub_pos.mpr hr.2), hc.contDiffOn.congr ?_⟩
  intro z hz
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases hy : y ∈ closedBall x δ
  · rw [indicator_of_mem hy]
  · have hdist : r ≤ ‖z - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      have hz' := mem_ball.mp hz.2
      rw [mem_closedBall, not_le] at hy
      linarith [dist_triangle y z x]
    rw [p.away hr.1 hdist, map_zero, map_zero]

/-- Monotonicity in the data for the actual convolution. -/
lemma moll_order (p : Kernel n) (hm : Margin Ω V δ) {x} (hx : x ∈ V)
    (hr : r ∈ Ioo 0 δ) {v w : Space n → EReal}
    (hv : LocallyIntegrableOn (fun y => (v y).toReal) Ω volume)
    (hw : LocallyIntegrableOn (fun y => (w y).toReal) Ω volume)
    (hle : ∀ y ∈ Ω, (v y).toReal ≤ (w y).toReal) : moll p v r x ≤ moll p w r x := by
  have hInt (f : Space n → EReal) (hf : LocallyIntegrableOn (fun y => (f y).toReal) Ω volume) :
      Integrable (fun y => (f y).toReal * p.scaled r (x-y)) volume := by
    have hk := isCompact_closedBall x δ
    have hi := ((hf.integrableOn_compact_subset (hm.2 x hx) hk).integrable_indicator
      hk.measurableSet).locallyIntegrable
    apply ((p.compact hr.1).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      hi (p.scaled_smooth r).continuous x).congr
    refine Eventually.of_forall fun y => ?_
    dsimp only
    by_cases hy : y ∈ closedBall x δ
    · rw [indicator_of_mem hy]; rfl
    · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
      rw [p.away hr.1 (hr.2.trans hy).le, map_zero, mul_zero]
  apply integral_mono (hInt v hv) (hInt w hw)
  intro y
  dsimp only
  by_cases hy : y ∈ closedBall x δ
  · exact mul_le_mul_of_nonneg_right (hle y (hm.2 x hx hy))
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.1.le _)) (p.nonneg _))
  · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
    rw [p.away hr.1 (hr.2.trans hy).le, mul_zero, mul_zero]

/-- Radial disintegration into spherical means. Monotonicity of spherical
means and their lower bound are the classical subharmonic inputs. -/
structure RadialData (p : Kernel n) (u : Space n → EReal) (V : Set (Space n)) (δ : ℝ) where
  ν : Measure (Ioc (0 : ℝ) 1)
  prob : IsProbabilityMeasure ν
  avg : Space n → ℝ → ℝ
  integrable : ∀ x ∈ V, ∀ r ∈ Ioo 0 δ, Integrable (fun t => avg x (r * t.val)) ν
  polar : ∀ x ∈ V, ∀ r ∈ Ioo 0 δ, moll p u r x = ∫ t, avg x (r * t.val) ∂ν
  rising : ∀ x ∈ V, MonotoneOn (avg x) (Ioo 0 δ)
  below : ∀ x ∈ V, ∀ r ∈ Ioo 0 δ, u x ≤ (avg x r : EReal)
  above : ∀ x ∈ V, ∀ r ∈ Ioo 0 δ, ∀ b : ℝ,
    (∀ y ∈ closedBall x r, u y ≤ (b : EReal)) → avg x r ≤ b

private lemma rad_mem (hr : r ∈ Ioo 0 δ) (t : Ioc (0 : ℝ) 1) :
    r * t.val ∈ Ioo 0 δ :=
  ⟨mul_pos hr.1 t.property.1, (mul_le_of_le_one_right hr.1.le t.property.2).trans_lt hr.2⟩

lemma RadialData.mono (D : RadialData p u V δ) {x} (hx : x ∈ V) :
    MonotoneOn (fun r => moll p u r x) (Ioo 0 δ) := by
  intro r hr s hs hrs
  dsimp
  rw [D.polar x hx r hr, D.polar x hx s hs]
  exact integral_mono (D.integrable x hx r hr) (D.integrable x hx s hs)
    fun t => D.rising x hx (rad_mem hr t) (rad_mem hs t)
      (mul_le_mul_of_nonneg_right hrs t.property.1.le)

lemma RadialData.limit (D : RadialData p u V δ) (hm : Margin Ω V δ)
    (hu : KConvex k Ω u) {x} (hx : x ∈ V) :
    Tendsto (fun r => (moll p u r x : EReal)) (𝓝[>] 0) (𝓝 (u x)) := by
  let _ := D.prob
  have hxΩ := hm.2 x hx (mem_closedBall_self hm.1.le)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,hba,ha⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    filter_upwards [(nhdsGT_basis 0).mem_of_mem hm.1] with r hr
    rw [D.polar x hx r hr]
    apply hba.trans_le
    apply EReal.coe_le_coe_iff.mpr
    simpa using integral_mono (integrable_const a) (D.integrable x hx r hr)
      (fun t => EReal.coe_le_coe_iff.mp (ha.le.trans (D.below x hx _ (rad_mem hr t))))
  · intro b hb
    obtain ⟨a,ha,hab⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    obtain ⟨c,hc,hca⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    have hlt : cut c u x < a := by
      rw [← EReal.coe_lt_coe_iff, cut_eq (hu.finiteAbove x hxΩ), max_eq_left hc.le]
      exact hca
    have he := (hu.trunc c).usc x hxΩ a hlt
    rw [nhdsWithin_eq_nhds.mpr (Ω.isOpen.mem_nhds hxΩ)] at he
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp he
    filter_upwards [(nhdsGT_basis 0).mem_of_mem hm.1, (nhdsGT_basis 0).mem_of_mem hε] with r hr hrε
    rw [D.polar x hx r hr]
    apply lt_of_le_of_lt _ hab
    apply EReal.coe_le_coe_iff.mpr
    have hh : (fun t : Ioc (0 : ℝ) 1 => D.avg x (r*t.val)) ≤ fun _ => a := by
      intro t
      apply D.above x hx _ (rad_mem hr t)
      intro y hy
      have hd := mul_le_of_le_one_right hr.1.le t.property.2
      have hyΩ := hm.2 x hx (closedBall_subset_closedBall (hd.trans hr.2.le) hy)
      have hcy : cut c u y < a := hs (closedBall_subset_ball (hd.trans_lt hrε.2) hy)
      rw [← EReal.coe_lt_coe_iff, cut_eq (hu.finiteAbove y hyΩ)] at hcy
      exact (le_max_right _ _).trans hcy.le
    simpa using integral_mono (D.integrable x hx r hr) (integrable_const a) hh

end TW2
