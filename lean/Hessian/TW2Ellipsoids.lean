import Hessian.TW2Distribution
import Mathlib.Probability.ConditionalProbability

/-! # Small ellipsoids for the proof of Lemma 2.2 -/
noncomputable section
open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped Matrix
namespace TW2
variable {n : ℕ}

private def form (B : Mat n) (x : Space n) : ℝ :=
  dotProduct x.ofLp (B *ᵥ x.ofLp)

private lemma form_cont (B : Mat n) : Continuous (form B) := by
  have hv : Continuous (fun x : Space n => x.ofLp) := PiLp.continuous_ofLp _ _
  exact hv.dotProduct (continuous_const.matrix_mulVec hv)

private lemma form_pos {B : Mat n} (hb : B.PosDef) {x : Space n} (hx : x ≠ 0) :
    0 < form B x := by
  have h : x.ofLp ≠ 0 := by
    intro he
    apply hx
    ext i
    exact congrFun he i
  simpa [form] using hb.dotProduct_mulVec_pos h

private lemma form_smul (B : Mat n) (x : Space n) (t : ℝ) :
    form B (t • x) = t^2 * form B x := by
  simp only [form, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, sq, mul_assoc]

private lemma small_sublevel {B : Mat n} (hb : B.PosDef) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, form B z ≤ c → ‖z‖ < ε := by
  have low : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ sphere (0 : Space n) ε, c < form B z := by
    by_cases h : (sphere (0 : Space n) ε).Nonempty
    · obtain ⟨z,hz,hm⟩ := (isCompact_sphere _ _).exists_isMinOn h (form_cont B).continuousOn
      have hp := form_pos hb (x := z) (by
        intro heq
        rw [heq, mem_sphere, dist_self] at hz
        exact he.ne hz)
      exact ⟨_,half_pos hp,fun _ hy => (half_lt_self hp).trans_le (hm hy)⟩
    · exact ⟨1,one_pos,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨c,hc,hc'⟩ := low
  refine ⟨c,hc,fun z hz => ?_⟩
  by_contra! h
  have hn := he.trans_le h
  let t := ε / ‖z‖
  have ht : 0 < t := div_pos he hn
  have ht1 : t ≤ 1 := (div_le_one hn).mpr h
  have hy : t • z ∈ sphere (0 : Space n) ε := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ hn.ne'
  have hlt := hc' _ hy
  rw [form_smul] at hlt
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left hz (sq_nonneg t)).trans
    (mul_le_of_le_one_left hc.le ht2))

theorem small_ellipsoids (A : Mat n) (hA : A.PosDef) : SmallMeans A := by
  intro x V hV
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨c,hc,hc'⟩ := small_sublevel hA.inv he
  let K := {y : Space n | form A⁻¹ (y-x) ≤ c}
  have hct : Continuous (fun y => form A⁻¹ (y-x)) := (form_cont _).comp (continuous_id.sub continuous_const)
  have hx : K ∈ 𝓝 x := hct.continuousAt.eventually (ge_mem_nhds (by simpa [form] using hc))
  have hb : K ⊆ ball x ε := fun y hy => by
    rw [mem_ball,dist_eq_norm]
    exact hc' _ hy
  have hk : IsCompact K := (isCompact_closedBall x ε).of_isClosed_subset
    (isClosed_le hct continuous_const) (hb.trans ball_subset_closedBall)
  have hp : 0 < volume K := Measure.measure_pos_of_mem_nhds volume hx
  let t : Mean (Space n) := ⟨x,K,mem_of_mem_nhds hx,hk,cond volume K,
    cond_isProbabilityMeasure_of_finite hp.ne' hk.measure_ne_top,ae_cond_mem hk.measurableSet⟩
  refine ⟨t, ⟨cond_absolutelyContinuous,rfl,√c,Real.sqrt_pos.mpr hc,?_⟩,rfl,hb.trans hs⟩
  rw [Real.sq_sqrt hc.le]
  rfl

theorem distribution_criterion {Ω : Domain n} {k : ℕ} (hk : 1 ≤ k)
    (h : LinearRepresentation Ω) (T : Distribution Ω ℝ ⊤) :
    (∃ u, Represents T u ∧ KConvex k Ω u) ↔ ∀ A : Mat n, Dual k A → PositiveFor T A :=
  lemma2_2 hk small_ellipsoids h

end TW2
