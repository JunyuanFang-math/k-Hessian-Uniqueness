import Hessian.MixedCone
import Hessian.NewtonBase
import Mathlib.Analysis.Convex.Integral
open MeasureTheory Filter Topology Metric Set Matrix
open scoped Matrix.Norms.Elementwise ENNReal

noncomputable section
namespace Hessian.ConeIntegral
variable {n k : ℕ} {K : Set (Point n)} {v : Point n → ℝ}

theorem closed (hk : k ≤ n) : IsClosed {A : Mat n | Chain.Admissible k A} := by
  simp_rw [Sigma.admissible_iff hk]
  exact isClosed_closure

theorem convex (hk : k ≤ n) : Convex ℝ {A : Mat n | Chain.Admissible k A} := by
  intro A hA B hB a b ha hb _
  exact ((show Chain.Admissible k A from hA).smul ha).add
    ((show Chain.Admissible k B from hB).smul hb) (ConeAddition.mixed hk)

private abbrev aux_norm {Z : Type*} [NormedAddCommGroup Z] : ContinuousENorm Z := inferInstance

local instance : ContinuousENorm (Mat n) := aux_norm

theorem integrated (hk : k ≤ n) (hc : IsCompact K)
    {F : Point n → Mat n} (hi : IntegrableOn F K volume)
    (ha : ∀ x ∈ K, Chain.Admissible k (F x)) :
    Chain.Admissible k (∫ x in K, F x) := by
  by_cases h : volume K = 0
  · rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure]
    simpa using Chain.rank_admissible k (0 : Point n)
  have hf := hc.measure_lt_top (μ := volume) |>.ne
  have H : Chain.Admissible k (⨍ x in K, F x) :=
    (convex hk).set_average_mem (closed hk) h hf ((ae_restrict_mem hc.measurableSet).mono ha) hi
  rw [← measure_smul_setAverage F hf]
  exact H.smul measureReal_nonneg

theorem hess_cont (hv : ∀ y ∈ K, ContDiffAt ℝ 2 v y) :
    ContinuousOn (hessian v) K := by
  have hd : ContinuousOn (fderiv ℝ (fderiv ℝ v)) K :=
    fun y hy => ((hv y hy).fderiv_right (m := 1)
      (by norm_num)).continuousAt_fderiv one_ne_zero |>.continuousWithinAt
  exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (hd.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- Nonnegative weighted averages of admissible Hessians are admissible. -/
theorem weighted (hk : k ≤ n) (hc : IsCompact K)
    (hv : ∀ y ∈ K, ContDiffAt ℝ 2 v y ∧ closedCone k (hessian v y))
    {g : Point n → ℝ} (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) :
    Chain.Admissible k (Matrix.of fun i j => ∫ y in K, g y * hessian v y i j) := by
  let F := fun y => g y • hessian v y
  have hi : IntegrableOn F K volume :=
    (hg.continuousOn.smul (hess_cont fun y hy => (hv y hy).1)).integrableOn_compact hc
  have h : Chain.Admissible k (∫ y in K, F y) := by
    apply integrated hk hc hi
    intro y hy
    have hs : (hessian v y)ᵀ = hessian v y := by
      ext i j
      exact (hv y hy).1.isSymmSndFDerivAt (by simp) _ _
    exact Chain.Admissible.smul ⟨hs,(hv y hy).2⟩ (h0 y)
  suffices Matrix.of (fun i j => ∫ y in K, g y * hessian v y i j) =
      (∫ y in K, F y) by rw [this]; exact h
  ext i j
  exact (Newton.entry i j).integral_comp_comm hi

end Hessian.ConeIntegral
