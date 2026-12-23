import Hessian.Recovery
import Hessian.Rescaling

/-! The assembly of Theorem 1.1 from the local Hessian theory and the
blow-up data. The assumptions below must still be established for the
Trudinger–Wang measure. They are parameters, never declarations of axioms. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Hessian

abbrev FieldOn (X : Type*) := X → EReal

def poles {X : Type*} (u v : FieldOn X) : Set X := {x | u x = ⊥ ∧ v x = ⊥}

noncomputable def stepSize (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)

theorem stepSize_pos (i : ℕ) : 0 < stepSize i := by unfold stepSize; positivity

theorem stepSize_anti : Antitone stepSize := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem shift_strict (x : EReal) (hx : x ≠ ⊤) (hb : x ≠ ⊥) (i : ℕ) :
    x + (↑(-stepSize i) : EReal) < x := by
  cases x using EReal.rec with
  | bot => exact (hb rfl).elim
  | top => exact (hx rfl).elim
  | coe x => rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; exact add_lt_of_neg_right _ (neg_neg_of_pos (stepSize_pos i))

theorem shift_exists {x y : EReal} (hy : y ≠ ⊤) (h : x < y) :
    ∃ i, x < y + (↑(-stepSize i) : EReal) := by
  cases y using EReal.rec with
  | bot => exact (not_lt_bot h).elim
  | top => exact (hy rfl).elim
  | coe y =>
    cases x using EReal.rec with
    | bot => exact ⟨0, by rw [← EReal.coe_add]; exact EReal.bot_lt_coe _⟩
    | top => exact (not_top_lt h).elim
    | coe x =>
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp h))
      refine ⟨i, ?_⟩
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      change stepSize i < y - x at hi
      linarith

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [OpensMeasurableSpace X]

noncomputable def shifted (v : FieldOn X) (i : ℕ) : FieldOn X := fun x => v x + ↑(-stepSize i)

/-- The strict-branch part of Lemma 2.1, translation invariance and the
compact upper bound for the translated approximations suffice for finite ties. -/
theorem finite_ties {u v : FieldOn X} (hu : Measurable u) (hv : Measurable v)
    (hu' : ∀ x, u x ≠ ⊤) (hv' : ∀ x, v x ≠ ⊤)
    {ν μ : Measure X} [ν.InnerRegular] {ρ : ℕ → Measure X}
    (hw : UpperOnCompacts ρ μ)
    (left : ∀ i, ν.restrict {x | shifted v i x < u x} ≤ ρ i)
    (right : ∀ i, ν.restrict {x | u x < shifted v i x} ≤ ρ i) :
    ν.restrict (poles u v)ᶜ ≤ μ := by
  have hm (i : ℕ) : Measurable (shifted v i) := hv.add measurable_const
  have hp : MeasurableSet (poles u v) :=
    (measurableSet_eq_fun hu measurable_const).inter (measurableSet_eq_fun hv measurable_const)
  let A := {x | v x ≤ u x ∧ u x ≠ ⊥}
  let B := fun i => {x | u x < shifted v i x}
  have hA : MeasurableSet A := (measurableSet_le hv hu).inter
    (measurableSet_eq_fun hu measurable_const).compl
  have sub (i : ℕ) : A ⊆ {x | shifted v i x < u x} := by
    intro x hx
    have hs : shifted v i x ≤ shifted u i x := add_le_add_left hx.1 _
    exact hs.trans_lt (shift_strict _ (hu' x) hx.2 i)
  refine recover_off_poles hp hw A B hA (fun i => measurableSet_lt hu (hm i))
    ?_ ?_ ?_ (fun i => (Measure.restrict_mono_set ν (sub i)).trans (left i)) right
  · intro i j hij x hx
    exact lt_of_lt_of_le hx (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (neg_le_neg (stepSize_anti hij))) _)
  · intro i; apply disjoint_left.mpr; intro x hx hy
    have hl : shifted v i x < u x := sub i hx
    exact hl.not_ge (le_of_lt (show u x < shifted v i x from hy))
  · intro x hx
    rcases lt_or_ge (u x) (v x) with h | h
    · exact Or.inr (mem_iUnion.mpr (shift_exists (hv' x) h))
    · exact Or.inl ⟨h, fun hbot => hx ⟨hbot, bot_unique (h.trans_eq hbot)⟩⟩

/-- Information required at the poles. In the application ρ i is the Hessian
measure of the maximum with multiplier t i after a common translation.
TangentData is produced on each patch by Zoom.ae_data. -/
structure PoleData (k : ℕ) (ν μ : Measure X) (𝒮 : Set X) where
  t : ℕ → ℝ
  range : ∀ i, t i ∈ Ioo (0 : ℝ) 1
  converge : Tendsto t atTop (𝓝 1)
  ρ : ℕ → Measure X
  upper : UpperOnCompacts ρ μ
  f : ℕ → X → ℝ
  meas : ∀ i, Measurable (f i)
  density : ∀ i, ν.withDensity (fun x => ENNReal.ofReal (f i x)) ≤ ρ i
  tangent : ∀ᵐ x ∂ν.restrict 𝒮, ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    Rescaling.TangentData k t (fun i => f i x) a b

theorem PoleData.recover {k : ℕ} {ν μ : Measure X} [ν.InnerRegular] {𝒮 : Set X}
    (D : PoleData k ν μ 𝒮) (h𝒮 : MeasurableSet 𝒮) : ν.restrict 𝒮 ≤ μ := by
  refine recover_on_poles h𝒮 D.upper (fun i x => ENNReal.ofReal (D.f i x))
    (fun i => (D.meas i).ennreal_ofReal) D.density ?_
  filter_upwards [D.tangent] with x hx
  obtain ⟨a, b, ha, hb, data⟩ := hx
  exact Rescaling.density_liminf D.range D.converge ha hb data

/-- A conditional reduction of the maximum principle. X denotes the open
domain, M is the (as yet unconstructed) measure operator. -/
structure MaximumInput (k : ℕ) (M : FieldOn X → Measure X) (u v : FieldOn X)
    (ν : Measure X) where
  regular : ν.InnerRegular
  measU : Measurable u
  measV : Measurable v
  noTopU : ∀ x, u x ≠ ⊤
  noTopV : ∀ x, v x ≠ ⊤
  upper : UpperOnCompacts (fun i => M (u ⊔ shifted v i)) (M (u ⊔ v))
  left : ∀ i, (M u).restrict {x | shifted v i x < u x} ≤ M (u ⊔ shifted v i)
  right : ∀ i, (M v).restrict {x | u x < shifted v i x} ≤ M (u ⊔ shifted v i)
  blowup : PoleData k ν (M (u ⊔ v)) (poles u v)

theorem maximum_of_inputs {k : ℕ} {M : FieldOn X → Measure X} {u v : FieldOn X}
    {ν : Measure X} (D : MaximumInput k M u v ν) (a : ν ≤ M u) (b : ν ≤ M v) :
    ν ≤ M (u ⊔ v) := by
  let _ := D.regular
  have hp : MeasurableSet (poles u v) :=
    (measurableSet_eq_fun D.measU measurable_const).inter
      (measurableSet_eq_fun D.measV measurable_const)
  exact glue hp (D.blowup.recover hp) (finite_ties D.measU D.measV D.noTopU D.noTopV
    D.upper (fun i => (Measure.restrict_mono_measure a _).trans (D.left i))
    (fun i => (Measure.restrict_mono_measure b _).trans (D.right i)))

end Hessian
