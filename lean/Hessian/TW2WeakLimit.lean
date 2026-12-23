import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Induction on exceptional sets and passage to Borel measures in Section 5 -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace TW2

abbrev PairIndex := ℕ × ℕ

/-- Scalar estimate after (5.6), (5.13), and (5.17). The lower order
error divided by ε bounds the lower order mass of the exceptional set.
The exponent is positive because the gradient exponent exceeds 2. -/
structure ErrorStep (a b : PairIndex → ℝ) where
  C : ℝ
  q : ℝ
  gt : 2 < q
  estimate : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ z in atTop,
    |b z| ≤ C * ε + C * (|a z| / ε) ^ ((1:ℝ)/2 - 1/q)

lemma ErrorStep.vanish {a b : PairIndex → ℝ} (H : ErrorStep a b)
    (ha : Tendsto a atTop (𝓝 0)) : Tendsto b atTop (𝓝 0) := by
  have hq := H.gt
  have hα : 0 < (1:ℝ)/2 - 1/H.q := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have small : Tendsto (fun ε : ℝ => H.C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul H.C
  obtain ⟨ε,hε,hε'⟩ := (((nhdsGT_basis (0:ℝ)).eventually_iff.mpr
    ⟨1, zero_lt_one, fun x hx => hx⟩ : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1).and
    (small.eventually (gt_mem_nhds hη))).exists
  have ht : Tendsto (fun z => H.C * ε + H.C * (|a z| / ε) ^ ((1:ℝ)/2 - 1/H.q))
      atTop (𝓝 (H.C * ε)) := by
    simpa only [abs_zero, zero_div, Real.zero_rpow hα.ne', mul_zero, add_zero] using
      (((ha.abs.div_const ε).rpow_const (Or.inr hα.le)).const_mul H.C).const_add (H.C * ε)
  filter_upwards [H.estimate ε hε.1 hε.2, ht.eventually (gt_mem_nhds hε')] with z hz hz'
  simpa [Real.dist_eq] using hz.trans_lt hz'

/-- For each requested test accuracy one can first approximate the test by
smooth local tests. Thus the coefficient of the last error may depend on η. -/
def TestEstimate (d : ℕ) (s : ℕ → ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ (a : ℕ → PairIndex → ℝ) (C : ℝ),
    Tendsto (a 0) atTop (𝓝 0) ∧ (∀ i < d, Nonempty (ErrorStep (a i) (a (i+1)))) ∧
    ∀ᶠ z : PairIndex in atTop, dist (s z.1) (s z.2) ≤ η + C * |a d z|

lemma test_cauchy {d : ℕ} {s : ℕ → ℝ} (H : TestEstimate d s) : CauchySeq s := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a,C,h0,hstep,hfinal⟩ := H (ε/2) (half_pos hε)
  have ht (i) (hi : i ≤ d) : Tendsto (a i) atTop (𝓝 0) := by
    induction i with
    | zero => exact h0
    | succ j ih => exact (hstep j hi).some.vanish (ih (Nat.le_of_succ_le hi))
  have hlim : Tendsto (fun z => ε/2 + C * |a d z|) atTop (𝓝 (ε/2)) := by
    simpa using (((ht d le_rfl).abs.const_mul C).const_add (ε/2))
  obtain ⟨p,hp⟩ := eventually_atTop.mp
    (hfinal.and (hlim.eventually (gt_mem_nhds (half_lt_self hε))))
  refine ⟨max p.1 p.2, fun m hm l hl => ?_⟩
  have hz := hp (m,l) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hl⟩
  exact hz.1.trans_lt hz.2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X]

abbrev Action (X : Type*) [TopologicalSpace X] := C_c(X, ℝ) →ₚ[ℝ] ℝ

def WeakTo (A : ℕ → Action X) (μ : Measure X) :=
  ∀ φ : C_c(X, ℝ), Tendsto (fun j => A j φ) atTop (𝓝 (∫ x, φ x ∂μ))

/-- Pointwise Cauchy positive functionals have a regular Borel limit.
No compactness or measure-existence assumption is used. -/
theorem weak_of_cauchy (A : ℕ → Action X)
    (hc : ∀ φ : C_c(X, ℝ), CauchySeq fun j => A j φ) :
    ∃ μ : Measure X, μ.Regular ∧ WeakTo A μ := by
  choose L hL using fun φ => cauchySeq_tendsto_of_complete (hc φ)
  let B : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq (hL (f + g))
        ((hL f).add (hL g)) (Eventually.of_forall fun j => map_add (A j) f g)
      map_smul' := fun c f => tendsto_nhds_unique_of_eventuallyEq (hL (c • f))
        ((hL f).const_mul c) (Eventually.of_forall fun j => map_smul (A j) c f) }
  let P : Action X := PositiveLinearMap.mk₀ B fun f hf =>
    ge_of_tendsto (hL f) (Eventually.of_forall fun j => (A j).map_nonneg hf)
  refine ⟨RealRMK.rieszMeasure P, inferInstance, fun φ => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hL φ

theorem weak_of_estimates {d : ℕ} (A : ℕ → Action X)
    (H : ∀ φ : C_c(X, ℝ), TestEstimate d fun j => A j φ) :
    ∃ μ : Measure X, μ.Regular ∧ WeakTo A μ :=
  weak_of_cauchy A fun φ => test_cauchy (H φ)

end TW2
