import Hessian.Dirichlet
/-! Accounting for the parts of the measure on and above the truncation level.
All convergence arguments here are in the Portmanteau formulation. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian

variable {X : Type*}

def cut (u : FieldOn X) (t : ℝ) : FieldOn X := u ⊔ fun _ => ↑(-t)
def above (u : FieldOn X) (t : ℝ) : Set X := {x | (↑(-t) : EReal) < u x}
def level (u : FieldOn X) (t : ℝ) : Set X := {x | u x = ↑(-t)}
def pole (u : FieldOn X) : Set X := {x | u x = ⊥}

/-- Test narrow convergence of finite measures by local weak convergence
together with convergence of the total masses. -/
def Narrow [MeasurableSpace X] [TopologicalSpace X] (ρ : ℕ → Measure X) (μ : Measure X) : Prop :=
  LocalWeak ρ μ ∧ Tendsto (fun i => ρ i univ) atTop (𝓝 (μ univ))

theorem above_mono (u : FieldOn X) : Monotone (above u) :=
  fun _ _ h _ hx => lt_of_le_of_lt (EReal.coe_le_coe (neg_le_neg h)) hx

theorem exhaust_above (u : FieldOn X) : (⋃ i : ℕ, above u (↑i + 1)) = (pole u)ᶜ := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩ he
    change u x = ⊥ at he
    exact (ne_of_gt ((EReal.bot_lt_coe _).trans (show (↑(-((i:ℝ)+1)) : EReal) < u x from hi))) he
  · intro hx
    change u x ≠ ⊥ at hx
    change ∃ i : ℕ, (↑(-((i:ℝ)+1)) : EReal) < u x
    generalize u x = z at *
    cases z using EReal.rec with
    | bot => exact (hx rfl).elim
    | top => exact ⟨0, EReal.coe_lt_top _⟩
    | coe z =>
      obtain ⟨i, hi⟩ := exists_nat_gt (-z)
      exact ⟨i, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

variable [MeasurableSpace X]

theorem tail_zero {u : FieldOn X} (hu : Measurable u)
    {μ : Measure X} [IsFiniteMeasure μ] (hp : μ (pole u) = 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => μ (above u (t i))ᶜ) atTop (𝓝 0) := by
  let S := fun i : ℕ => (above u (↑i + 1))ᶜ
  have hd : Antitone S := fun i j h => compl_subset_compl.mpr
    (above_mono u (by exact_mod_cast Nat.add_le_add_right h 1))
  have hS : (⋂ i, S i) = pole u := by
    unfold S
    rw [← compl_iUnion, exhaust_above, compl_compl]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (s := S)
    (fun i => (measurableSet_lt measurable_const hu).compl.nullMeasurableSet)
    hd ⟨0, measure_ne_top μ _⟩
  rw [hS, hp] at lim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨i, hi⟩ := ((ENNReal.tendsto_nhds_zero.mp lim) ε he).exists
  filter_upwards [ht.eventually (eventually_ge_atTop ((i : ℝ) + 1))] with j hj
  exact le_trans (measure_mono (compl_subset_compl.mpr (above_mono u hj))) hi

/-- Adding the missing diffuse tail to the sequence gives the fixed diffuse
measure plus the level measures. The error tends to zero on every Borel set. -/
theorem weak_split [TopologicalSpace X] {u : FieldOn X} (hu : Measurable u)
    {d s : Measure X} [IsFiniteMeasure d] (hp : d (pole u) = 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ρ layers : ℕ → Measure X} (eqn : ∀ i, ρ i = d.restrict (above u (t i)) + layers i) :
    LocalWeak ρ (d + s) ↔ LocalWeak layers s := by
  have hlim := tail_zero hu hp ht
  have both (A : Set X) :
      limsup (fun i => ρ i A) atTop = d A + limsup (fun i => layers i A) atTop ∧
      liminf (fun i => ρ i A) atTop = d A + liminf (fun i => layers i A) atTop := by
    let b := fun i => d.restrict (above u (t i))ᶜ A
    have hb : Tendsto b atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) ?_
      intro i
      exact (measure_mono (μ := d.restrict (above u (t i))ᶜ)
        (subset_univ A)).trans_eq (Measure.restrict_apply_univ _)
    have eq : (fun i => ρ i A) + b = (fun y => d A + y) ∘ (fun i => layers i A) := by
      funext i
      have hm : MeasurableSet (above u (t i)) := measurableSet_lt measurable_const hu
      have de := congrArg (fun ν : Measure X => ν A) (Measure.restrict_add_restrict_compl (μ := d) hm)
      simp only [add_apply] at de
      simp only [Pi.add_apply, eqn i, add_apply, b, Function.comp_apply]
      rw [add_right_comm, de]
    have mono : Monotone (fun y : ℝ≥0∞ => d A + y) := fun _ _ h => add_le_add_right h _
    have hc : Continuous (fun y : ℝ≥0∞ => d A + y) := continuous_const.add continuous_id
    constructor
    · rw [← ENNReal.limsup_add_of_right_tendsto_zero hb, eq]
      exact (mono.map_limsup_of_continuousAt _ hc.continuousAt).symm
    · rw [← ENNReal.liminf_add_of_right_tendsto_zero hb, eq]
      exact (mono.map_liminf_of_continuousAt _ hc.continuousAt).symm
  unfold LocalWeak UpperOnCompacts
  simp only [fun A => (both A).1, fun A => (both A).2, add_apply,
    ENNReal.add_le_add_iff_left (measure_ne_top d _)]

theorem level_mass {u : FieldOn X} (hu : Measurable u) {d s ν layer : Measure X}
    [IsFiniteMeasure d] {t : ℝ} (eqn : ν = d.restrict (above u t) + layer)
    (mass : ν univ = (d + s) univ) :
    layer univ = s univ + d (above u t)ᶜ := by
  have hm : MeasurableSet (above u t) := measurableSet_lt measurable_const hu
  apply (ENNReal.add_right_inj (measure_ne_top d (above u t))).mp
  rw [eqn, add_apply, Measure.restrict_apply_univ, add_apply] at mass
  rw [mass, ← add_assoc, add_right_comm (d (above u t)), measure_add_measure_compl hm]

/-- Uniqueness of the measure carried on a level, and reconstruction from
the two strict branches. -/
theorem split_level {u : FieldOn X} (hu : Measurable u) {d ν : Measure X} {t : ℝ}
    (up : ν.restrict (above u t) = d.restrict (above u t))
    (down : ν {x | u x < ↑(-t)} = 0) :
    ν = d.restrict (above u t) + ν.restrict (level u t) ∧
    ν.restrict (level u t) (level u t)ᶜ = 0 := by
  have hm : MeasurableSet (above u t) := measurableSet_lt measurable_const hu
  have hl : MeasurableSet (level u t) := measurableSet_eq_fun hu measurable_const
  have he : ν.restrict (above u t)ᶜ = ν.restrict (level u t) := by
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp down] with x hx
    exact ⟨fun h => le_antisymm (le_of_not_gt h) (le_of_not_gt hx),
      fun h => not_lt_of_ge (le_of_eq h)⟩
  constructor
  · rw [← he, ← up, Measure.restrict_add_restrict_compl hm]
  · rw [Measure.restrict_apply hl.compl, compl_inter_self, measure_empty]

end Hessian
