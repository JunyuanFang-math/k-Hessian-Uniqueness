import Hessian.EstLift
import Hessian.EstWeightTest
import Hessian.EstOrdered

/-! Transfer the one-sided comparison to continuous admissible weights. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {a b : ℕ → FieldOn D} {f g : FieldOn D}

open TW2Bridge
variable {U V : Set (TW2.Space n)} {χ : Point n → ℝ} {δ : ℝ}


open scoped CompactlySupported

lemma corr_chart (hk : 1 ≤ k) (hD : IsOpen D)
    (hU : TW2.Interior U (coord n ⁻¹' D)) (hV : TW2.Interior V U)
    (hc : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) (hi : tsupport χ ⊆ D)
    (hVχ : tsupport (χ ∘ coord n) ⊆ V) (δ : ℝ)
    {u w : Point n → ℝ} (hu : TW2.SmoothK k U (u ∘ coord n)) (hw : ContDiff ℝ 2 w) :
    (∫ x, corr χ δ (fun y : D => ↑(w y.val)) x ∂smoothMeasure k D u) =
      ∫ y in V, TW2.weightedTest (χ ∘ coord n) (w ∘ coord n) δ y *
        TW2.F k (u ∘ coord n) y := by
  let φ := corr χ δ (fun y : D => ↑(w y.val))
  have hφ : Continuous φ := by
    unfold φ corr
    simp only [EReal.toReal_coe]
    have h := hw.continuous
    have h' := hc.continuous
    fun_prop
  let ψ := TW2.weightedTest (χ ∘ coord n) (w ∘ coord n) δ
  have he (x : D) : ψ (chart D x) = φ x := by
    simp [φ,ψ,corr,TW2.weightedTest,chart]
  have hψ : tsupport ψ ⊆ V := by
    apply Set.Subset.trans _ hVχ
    apply closure_mono
    intro y hy h
    apply hy
    unfold ψ TW2.weightedTest
    rw [h]
    ring
  exact (chart_measure hk hD hU hV hu ⟨⟨φ,hφ⟩,corr_compact hs hi _ _⟩ ψ hψ he).2


lemma corr_comparison (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (hU : TW2.Interior U (coord n ⁻¹' D)) (hV : TW2.Interior V U)
    (hc : ContDiff ℝ 2 χ) (hs : HasCompactSupport χ) (hi : tsupport χ ⊆ D)
    (hVχ : tsupport (χ ∘ coord n) ⊆ V) (hd : 0 < δ)
    (ha : Decreases k a f) (hn : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, ∀ (i : ℕ) (v w : Point n → ℝ), ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      TW2.SmoothK k U (v ∘ coord n) → TW2.SmoothK k U (w ∘ coord n) →
      (∀ x ∈ V, w (coord n x) ≤ v (coord n x)) →
      (∫ x, corr χ δ (a i) x ∂smoothMeasure k D w) ≤
        (∫ x, corr χ δ (a i) x ∂smoothMeasure k D v) +
          C * ∫ x in V, TW2.mixGap (k-1) (v ∘ coord n) (w ∘ coord n) x := by
  obtain ⟨L,hL⟩ := smooth_weights hk hkn hD hU ha hn
  obtain ⟨C,_,hC⟩ := TW2.weighted_comparison hk hkn hU.isOpen hV
    (hc.comp (coord n).contDiff) hVχ hd L
  refine ⟨C,?_⟩
  intro i v w hv hw hv' hw' hle
  obtain ⟨z,hz,hz',hb,he⟩ := hL i
  let _ := smooth_finite hD k hw
  let _ := smooth_finite hD k hv
  have hx (x : D) (h : x.val ∈ tsupport χ) : x ∈ chart D ⁻¹' closure U := by
    refine subset_closure (hV.sub (hVχ ?_))
    rw [show tsupport (χ ∘ coord n) = coord n ⁻¹' tsupport χ from tsupport_comp_eq_preimage χ (coord n).toHomeomorph]
    simpa [chart] using h
  have ht (μ : Measure D) [IsFiniteMeasureOnCompacts μ] :=
    corr_limit (μ := μ) (ha.admissible i) (ha.cont i) (ha.finite i) hc.continuous hs hi δ hz
      (fun l x h => he l x (hx x h))
  refine le_of_tendsto_of_tendsto (ht _) ((ht _).add_const _) ?_
  apply Eventually.of_forall
  intro l
  dsimp only
  rw [corr_chart hk hD hU hV hc hs hi hVχ δ hw' (hz l),
      corr_chart hk hD hU hV hc hs hi hVχ δ hv' (hz l)]
  exact hC _ _ _ hv' hw' (hz' l) ((hz l).comp (coord n).contDiff) hle
    (fun y hy => hb l y (hV.sub hy))

end Hessian.Locality
