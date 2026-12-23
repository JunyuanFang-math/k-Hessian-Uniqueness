import Hessian.EstTransfer
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Continuous tests are approximated on their original support.
Convergence on one smooth cutoff controls the approximation error. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian

def SmoothTests (n k : ℕ) : Prop :=
  ∀ {U V : Set (TW2.Space n)}, IsOpen U → TW2.Interior V U →
    ∀ (w : ℕ → TW2.FieldFn n),
    (∀ᶠ i in atTop, TW2.SmoothK k U (w i) ∧ IntegrableOn (w i) U volume) →
    (∃ M : ℝ, ∀ᶠ i in atTop, TW2.size U (w i) ≤ M) →
    Tendsto (fun z : ℕ × ℕ => ∫ x in U, |w z.1 x - w z.2 x|) atTop (𝓝 0) →
    ∀ φ : TW2.FieldFn n, ContDiff ℝ 2 φ → tsupport φ ⊆ V →
      CauchySeq (fun i => ∫ x in V, φ x * TW2.F k (w i) x)

private theorem test_error {n k : ℕ} {U V : Set (TW2.Space n)}
    {u φ ψ χ : TW2.FieldFn n} {δ : ℝ} (hk : 1 ≤ k) (hU : IsOpen U)
    (hV : TW2.Interior V U) (hu : TW2.SmoothK k U u)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hχ : Continuous χ)
    (h : ∀ x, |φ x - ψ x| ≤ δ * χ x) :
    dist (∫ x in V, φ x * TW2.F k u x) (∫ x in V, ψ x * TW2.F k u x) ≤
      δ * ∫ x in V, χ x * TW2.F k u x := by
  have hf := TW2.continuous_F hU hu.1 k
  have h₁ : IntegrableOn (fun x => φ x * TW2.F k u x) V volume := hV.int (hφ.continuousOn.mul hf)
  have h₂ : IntegrableOn (fun x => ψ x * TW2.F k u x) V volume := hV.int (hψ.continuousOn.mul hf)
  have h₃ : IntegrableOn (fun x => χ x * TW2.F k u x) V volume := hV.int (hχ.continuousOn.mul hf)
  rw [Real.dist_eq, ← integral_sub h₁ h₂, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_on (h₁.sub h₂).abs (h₃.const_mul δ) hV.isOpen.measurableSet
  intro x hx
  have hn : 0 ≤ TW2.F k u x := (hu.2 _ (hV.sub hx)).2 k hk le_rfl
  simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg hn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) hn

theorem tests_of_smooth_pos {n k : ℕ} (hk : 1 ≤ k) (ht : SmoothTests n k) :
    EuclideanTests n k := by
  intro U V hU hV w hw hb hd φ hφ hs
  have hc := hV.compact.of_isClosed_subset (isClosed_tsupport φ) (hs.trans subset_closure)
  obtain ⟨S,hS,hsub⟩ := TW2.inside_window hV.isOpen hc hs
  obtain ⟨χ,hχ,hpos,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    hS.isOpen (isClosed_tsupport _) hsub
  have hχV : tsupport χ ⊆ V := (closure_mono hχs.subset).trans hS.inside
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (ht hU hV w hw hb hd χ hχ hχV)
  have hbound := hc.eventually (gt_mem_nhds (show c < |c| + 1 by linarith [le_abs_self c]))
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (show (0:ℝ) < ε / 3 by linarith) (|c| + 1)
  obtain ⟨ψ,hψ,happrox,hsψ⟩ := hφ.exists_contDiff_approx 2 (continuous_const (y := δ))
    (fun _ => hδ)
  have hts : tsupport ψ ⊆ tsupport φ := closure_mono hsψ
  have hdiff (x) : |φ x - ψ x| ≤ δ * χ x := by
    by_cases hx : x ∈ tsupport φ
    · rw [(hχ1 x).mp hx, mul_one, abs_sub_comm, ← Real.dist_eq]
      exact (happrox x).le
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport
        (f := ψ) (fun h => hx (hts h)), sub_zero, abs_zero]
      exact mul_nonneg hδ.le (hpos (mem_range_self _)).1
  have hclose : ∀ᶠ i in atTop,
      dist (∫ x in V, φ x * TW2.F k (w i) x) (∫ x in V, ψ x * TW2.F k (w i) x) < ε / 3 := by
    filter_upwards [hw,hbound] with i hi hi'
    refine (test_error hk hU hV hi.1 hφ hψ.continuous hχ.continuous hdiff).trans_lt ?_
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right hi' hδ).trans hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclose
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (ht hU hV w hw hb hd ψ hψ (hts.trans hs))
    (ε / 3) (by linarith)
  refine ⟨max N M, fun i hi j hj => ?_⟩
  have hi' := hN i ((le_max_left _ _).trans hi)
  have hj' := hN j ((le_max_left _ _).trans hj)
  have hij := hM i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  refine (dist_triangle4_right _ _ (∫ x in V, ψ x * TW2.F k (w i) x)
    (∫ x in V, ψ x * TW2.F k (w j) x)).trans_lt ?_
  linarith

theorem tests_of_smooth {n k : ℕ} (hk : 2 ≤ k) (_hkn : k ≤ n) (ht : SmoothTests n k) :
    EuclideanTests n k := by
  exact tests_of_smooth_pos (by omega) ht

end Hessian
