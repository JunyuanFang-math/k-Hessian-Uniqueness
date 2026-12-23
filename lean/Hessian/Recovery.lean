import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Measure arguments in Sections 2, 3 and 5. The topological space can be
the domain itself. All measures and integrals in this file are mathlib objects. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Hessian
variable {X : Type*} [MeasurableSpace X]

/-- Glue two lower bounds on disjoint measurable pieces. No finiteness required. -/
theorem glue {μ ν : Measure X} {E : Set X} (hE : MeasurableSet E)
    (onE : ν.restrict E ≤ μ) (offE : ν.restrict Eᶜ ≤ μ) : ν ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  have a := Measure.le_iff'.mp onE (s ∩ E)
  have b := Measure.le_iff'.mp offE (s ∩ Eᶜ)
  rw [Measure.restrict_apply' hE, inter_assoc, inter_self] at a
  rw [Measure.restrict_apply' hE.compl, inter_assoc, inter_self] at b
  rw [← measure_inter_add_sdiff (μ := ν) s hE, ← measure_inter_add_sdiff (μ := μ) s hE,
    sdiff_eq]
  exact add_le_add a b

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

/-- The compact-set upper bound used from local weak convergence. -/
def UpperOnCompacts (ρ : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ K : Set X, IsCompact K → limsup (fun i => ρ i K) atTop ≤ μ K

/-- The last step of Section 4 on the common pole set. Test on compact sets
and use inner regularity to avoid any boundary regularity requirement. -/
theorem recover_on_poles {ν μ : Measure X} [ν.InnerRegular] {𝒮 : Set X}
    (h𝒮 : MeasurableSet 𝒮) {ρ : ℕ → Measure X} (hw : UpperOnCompacts ρ μ)
    (f : ℕ → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hac : ∀ i, ν.withDensity (f i) ≤ ρ i)
    (hd : ∀ᵐ x ∂ν.restrict 𝒮, 1 ≤ liminf (fun i => f i x) atTop) :
    ν.restrict 𝒮 ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.restrict_apply hs, (hs.inter h𝒮).measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcompact => ?_
  have hsub : K ⊆ 𝒮 := hK.trans inter_subset_right
  have hdK : ∀ᵐ x ∂ν.restrict K, 1 ≤ liminf (fun i => f i x) atTop := by
    apply (ae_restrict_iff' hcompact.measurableSet).mpr
    exact ((ae_restrict_iff' h𝒮).mp hd).mono fun x h hx => h (hsub hx)
  calc
    ν K = ∫⁻ (_ : X) in K, (1 : ℝ≥0∞) ∂ν := (setLIntegral_one K).symm
    _ ≤ ∫⁻ x in K, liminf (fun i => f i x) atTop ∂ν := lintegral_mono_ae hdK
    _ ≤ liminf (fun i => ∫⁻ x in K, f i x ∂ν) atTop := lintegral_liminf_le hf
    _ ≤ liminf (fun i => ρ i K) atTop := by
      refine liminf_le_liminf ?_
      exact Eventually.of_forall fun i => by
        rw [← withDensity_apply (f i) hcompact.measurableSet]
        exact Measure.le_iff'.mp (hac i) K
    _ ≤ limsup (fun i => ρ i K) atTop := liminf_le_limsup
    _ ≤ μ K := hw K hcompact
    _ ≤ μ s := measure_mono (hK.trans inter_subset_left)

/-- The two branches of the shifted maximum control A and B i, respectively.
This gives the lower bound off 𝒮, including finite ties. -/
theorem recover_off_poles {ν μ : Measure X} [ν.InnerRegular] {𝒮 : Set X}
    (h𝒮 : MeasurableSet 𝒮) {ρ : ℕ → Measure X} (hw : UpperOnCompacts ρ μ)
    (A : Set X) (B : ℕ → Set X) (hA : MeasurableSet A)
    (hB : ∀ i, MeasurableSet (B i)) (hm : Monotone B)
    (hd : ∀ i, Disjoint A (B i)) (cover : 𝒮ᶜ ⊆ A ∪ ⋃ i, B i)
    (ha : ∀ i, ν.restrict A ≤ ρ i) (hb : ∀ i, ν.restrict (B i) ≤ ρ i) :
    ν.restrict 𝒮ᶜ ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.restrict_apply hs, (hs.inter h𝒮.compl).measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcompact => ?_
  let D := fun i => (K ∩ A) ∪ (K ∩ B i)
  have hmono : Monotone D := fun i l hil =>
    union_subset_union Subset.rfl (inter_subset_inter Subset.rfl (hm hil))
  have hcover : K ⊆ ⋃ i, D i := by
    intro x hx
    rcases cover (hK hx).2 with ha' | hb'
    · exact mem_iUnion.mpr ⟨0, Or.inl ⟨hx, ha'⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb'
      exact mem_iUnion.mpr ⟨i, Or.inr ⟨hx, hi⟩⟩
  have hbound (i : ℕ) : ν (D i) ≤ ρ i K := by
    have dis : Disjoint (K ∩ A) (K ∩ B i) :=
      (hd i).mono inter_subset_right inter_subset_right
    have a := Measure.le_iff'.mp (ha i) (K ∩ A)
    have b := Measure.le_iff'.mp (hb i) (K ∩ B i)
    rw [Measure.restrict_apply' hA, inter_assoc, inter_self] at a
    rw [Measure.restrict_apply' (hB i), inter_assoc, inter_self] at b
    apply le_trans _ (measure_mono (μ := ρ i)
      (show D i ⊆ K from union_subset inter_subset_left inter_subset_left))
    unfold D
    rw [measure_union dis (hcompact.measurableSet.inter (hB i)),
        measure_union dis (hcompact.measurableSet.inter (hB i))]
    exact add_le_add a b
  calc
    ν K ≤ ν (⋃ i, D i) := measure_mono hcover
    _ = limsup (fun i => ν (D i)) atTop := (tendsto_measure_iUnion_atTop (μ := ν) hmono).limsup_eq.symm
    _ ≤ limsup (fun i => ρ i K) atTop := limsup_le_limsup (Eventually.of_forall hbound)
    _ ≤ μ K := hw K hcompact
    _ ≤ μ s := measure_mono (hK.trans inter_subset_left)

end Hessian
