import Hessian.EstUniform
import Hessian.EstTW3Test
import Hessian.SmoothIBP

/-! Ordered smooth approximation on a prescribed compact set, with simultaneous
control of finitely many test integrals at each stage. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {b : ℕ → FieldOn D} {g : FieldOn D}

theorem smooth_finite (hD : IsOpen D) (k : ℕ) {u : Point n → ℝ}
    (hu : ContDiff ℝ 2 u) : IsFiniteMeasureOnCompacts (smoothMeasure k D u) := by
  let _ := finite_dx hD
  constructor
  intro K hK
  have hc : Continuous (fun x : D => F k u x.val) :=
    (SmoothIBP.continuous_F k hu).comp continuous_subtype_val
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc.continuousOn
  rw [smoothMeasure, withDensity_apply _ hK.measurableSet]
  apply lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal B)
    measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (hB ⟨x,hx,rfl⟩)))
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem exhaustion_covers (E : CompactExhaustion D)
    {K : Set D} (hK : IsCompact K) : ∀ᶠ i in atTop, K ⊆ E i := by
  obtain ⟨j,hj⟩ := E.exists_superset_of_isCompact hK
  exact (eventually_ge_atTop j).mono fun _ h => hj.trans (E.subset h)

/-- Select one smooth majorant on the given compact set, checking the
first test integrals against the Hessian measure of the finite function. -/
private theorem finite_pick (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (hg : HasHessian k g (N g)) (hcont : Continuous g) (hfin : ∀ x, g x ≠ ⊥)
    {K : Set D} (hK : IsCompact K) (φ : ℕ → D → ℝ) (hc : ∀ i, Continuous (φ i))
    (hs : ∀ i, HasCompactSupport (φ i)) (hn : ∀ i x, 0 ≤ φ i x) (i : ℕ) :
    ∃ u : Point n → ℝ, ContDiff ℝ 2 u ∧
      (∀ x ∈ K, closedCone k (hessian u x.val) ∧ (g x).toReal ≤ u x.val ∧
        u x.val ≤ (g x).toReal + (tol i - tol (i+1))) ∧
      ∀ j : ℕ, j ≤ i → |(∫ x, φ j x ∂smoothMeasure k D u) - (∫ x, φ j x ∂N g)| ≤ tol i := by
  let _ := hD.locallyCompactSpace
  let _ := hg.radon.1
  let E := CompactExhaustion.choice D
  choose w hw he using fun m => uniform_above hk hkn hD hg.admissible hcont hfin
    (hK.union (E.isCompact m)) (tol_pos m)
  have hl : LocalL1 (dx D) (fun _ => g) g := by
    intro S _
    simp
  have ha : Approximates k g w := by
    apply close_approx hD hl hw
    intro S hS
    filter_upwards [exhaustion_covers E hS] with m hm
    exact fun x hx => he m x (Or.inr (hm hx))
  have ht (j : ℕ) := (hg.weak w ha).tendsto_test (fun m => smooth_finite hD k (hw m))
    (hc j) (hs j) (hn j)
  have ht' : ∀ᶠ m in atTop, ∀ j ∈ Iic i,
      |(∫ x, φ j x ∂smoothMeasure k D (w m)) - (∫ x, φ j x ∂N g)| ≤ tol i := by
    apply (eventually_all_finite (finite_Iic i)).mpr
    intro j _
    filter_upwards [(Metric.tendsto_nhds.mp (ht j)) _ (tol_pos i)] with m hm
    rw [Real.dist_eq] at hm
    exact hm.le
  have hδ : 0 < tol i - tol (i+1) := sub_pos.mpr (tol_anti (Nat.lt_succ_self i))
  obtain ⟨m,hm,hm'⟩ := (ht'.and (tol_zero.eventually_lt_const hδ)).exists
  refine ⟨w m,hw m,?_,hm⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := he m x (Or.inl hx)
  exact ⟨h₁,h₂,h₃.trans (add_le_add le_rfl hm'.le)⟩

/-- The shift by the next tolerance orders successive regularizations on K
and leaves their Hessian measures unchanged. -/
theorem ordered_diagonal (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v)) (hg : Phi k g) (hb : Decreases k b g)
    {K : Set D} (hK : IsCompact K) (φ : ℕ → D → ℝ) (hc : ∀ i, Continuous (φ i))
    (hs : ∀ i, HasCompactSupport (φ i)) (hn : ∀ i x, 0 ≤ φ i x) :
    ∃ v : ℕ → Point n → ℝ, Approximates k g v ∧ (∀ i, ContDiff ℝ 2 (v i)) ∧
      (∀ x ∈ K, Antitone fun i => v i x.val) ∧
      ∀ i j : ℕ, j ≤ i → |(∫ x, φ j x ∂smoothMeasure k D (v i)) -
        (∫ x, φ j x ∂N (b i))| ≤ tol i := by
  let _ := hD.locallyCompactSpace
  let E := CompactExhaustion.choice D
  choose u hu he ht using fun i => finite_pick hk hkn hD (graph (hb.admissible i))
    (hb.cont i) (hb.finite i) (hK.union (E.isCompact i)) φ hc hs hn i
  let v := fun i y => u i y + tol (i+1)
  have hv (i) : ContDiff ℝ 2 (v i) := (hu i).add contDiff_const
  have hclose (i) (x : D) (hx : x ∈ K ∪ E i) :
      closedCone k (hessian (v i) x.val) ∧ (b i x).toReal + tol (i+1) ≤ v i x.val ∧
      v i x.val ≤ (b i x).toReal + tol i := by
    obtain ⟨h₁,h₂,h₃⟩ := he i x hx
    dsimp only [v]
    rw [hessian_shift]
    exact ⟨h₁,add_le_add h₂ le_rfl, by linarith only [h₃]⟩
  refine ⟨v,close_approx hD (hb.localL1 graph hg) hv ?_,hv,?_,?_⟩
  · intro S hS
    filter_upwards [exhaustion_covers E hS] with i hi
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hclose i x (Or.inr (hi hx))
    exact ⟨h₁,(le_add_of_nonneg_right (tol_pos _).le).trans h₂,h₃⟩
  · intro x hx
    apply antitone_nat_of_succ_le
    intro i
    have hm := EReal.toReal_le_toReal (hb.mono (Nat.le_succ i) x)
      (hb.finite (i+1) x) ((hb.admissible i).noTop x)
    exact (hclose (i+1) x (Or.inl hx)).2.2.trans
      ((add_le_add hm le_rfl).trans (hclose i x (Or.inl hx)).2.1)
  · intro i j hji
    have hμ : smoothMeasure k D (v i) = smoothMeasure k D (u i) := by
      simp only [smoothMeasure, v, F, hessian_shift]
    rw [hμ]
    exact ht i j hji

end Hessian.Locality
