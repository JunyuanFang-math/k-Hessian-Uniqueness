import Hessian.Model

/-!
# Diagonal selection for the smooth approximation graph

This is the diagonal argument of Trudinger and Wang, Hessian measures II,
in the local L¹ formulation of the project. The eventual condition `P`
allows the choice of an approximant to satisfy a further estimate on its
Hessian measure.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Hessian

theorem approximates_diagonal {n k : ℕ} {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    {v : ℕ → FieldOn Ω} {u : FieldOn Ω} (hv : ∀ i, Measurable (v i))
    (hu : LocalL1 (dx Ω) v u) {w : ℕ → ℕ → Point n → ℝ}
    (hw : ∀ i, Approximates k (v i) (w i)) {P : ℕ → ℕ → Prop}
    (hP : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ s : ℕ → ℕ, (∀ i, P i (s i)) ∧ Approximates k u (fun i => w i (s i)) := by
  let _ := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  let ε := fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))
  have hε (i : ℕ) : 0 < ε i := ENNReal.ofReal_pos.mpr
    (div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have pick (i : ℕ) : ∃ j, P i j ∧
      (∀ x ∈ E i, ContDiffAt ℝ 2 (w i j) x.val ∧ closedCone k (hessian (w i j) x.val)) ∧
      (∫⁻ x in E i, ENNReal.ofReal |w i j x.val - (v i x).toReal| ∂dx Ω) < ε i := by
    have ht := (hw i).1 (E i) (E.isCompact i)
    exact ((hP i).and (((hw i).2 _ (E.isCompact i)).and
      (ht.eventually (gt_mem_nhds (hε i))))).exists
  choose s hs hc he using pick
  have covers (K : Set Ω) (hK : IsCompact K) : ∀ᶠ i in atTop, K ⊆ E i := by
    obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hK
    exact (eventually_ge_atTop j).mono fun _ h => hj.trans (E.subset h)
  refine ⟨s, hs, ?_, ?_⟩
  · intro K hK
    have ht := hlim.add (hu K hK)
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [covers K hK] with i hi
    have hc' : ContinuousOn (fun x : Ω => w i (s i) x.val) K :=
      fun x hx => ((hc i x (hi hx)).1.continuousAt.comp
        (continuous_subtype_val (p := fun x => x ∈ Ω)).continuousAt).continuousWithinAt
    have hm : AEMeasurable
        (fun x : Ω => ENNReal.ofReal |w i (s i) x.val - (v i x).toReal|) ((dx Ω).restrict K) :=
      ((hc'.aemeasurable hK.measurableSet).sub (hv i).ereal_toReal.aemeasurable).norm.ennreal_ofReal
    refine le_trans ?_ (add_le_add ((lintegral_mono_set hi).trans (he i).le) le_rfl)
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  · intro K hK
    exact (covers K hK).mono fun i hi x hx => hc i x (hi hx)

end Hessian
