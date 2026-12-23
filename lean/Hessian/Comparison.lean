import Hessian.Maximum
import Mathlib.MeasureTheory.Measure.Sub

/-! The local and weak-boundary comparisons. All PDE inputs, including the
ones for the maximum principle, occur as explicit theorem parameters. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian

variable {X : Type*} [MeasurableSpace X]

/-- Positive part of a difference. The infimum here is the lattice
infimum of measures, not the pointwise minimum on sets. -/
theorem mass_defect (a b : Measure X) [IsFiniteMeasure a] :
    a univ - (a ⊓ b) univ ≤ (a - b) univ := by
  have hsmall : a ⊓ b ≤ a := inf_le_left
  let _ := isFiniteMeasure_of_le a hsmall
  rw [← Measure.sub_apply MeasurableSet.univ hsmall]
  suffices h : a - (a ⊓ b) ≤ a - b from Measure.le_iff'.mp h _
  rw [Measure.sub_def (μ := a) (ν := b)]
  apply le_sInf
  intro d hd
  change a ≤ d + b at hd
  apply Measure.sub_le_of_le_add
  apply Measure.le_iff.mpr
  intro s hs
  rw [add_apply, add_comm, ← tsub_le_iff_right, Measure.inf_apply hs]
  apply le_sInf
  rintro m ⟨t, rfl⟩
  have ht := Measure.le_iff'.mp hd (tᶜ ∩ s)
  rw [add_apply] at ht
  apply tsub_le_iff_right.mpr
  calc
    a s = a (t ∩ s ∪ tᶜ ∩ s) := by rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    _ ≤ a (t ∩ s) + a (tᶜ ∩ s) := measure_union_le _ _
    _ ≤ a (t ∩ s) + (d s + b (tᶜ ∩ s)) :=
      add_le_add_right (ht.trans (add_le_add_left (measure_mono inter_subset_right) _)) _
    _ = _ := by rw [add_comm (d s), add_assoc]

/-- Integrating an extra lower bound on a measurable subset of a set K.
This version also covers solutions of infinite mass on the whole domain. -/
theorem gain_on_subset {ν ρ : Measure X} (h : ν ≤ ρ) {K E : Set X}
    (he : MeasurableSet E) (hEK : E ⊆ K) {c : ℝ≥0∞} (gain : ν E + c ≤ ρ E) :
    ν K + c ≤ ρ K := by
  rw [← measure_inter_add_sdiff (μ := ν) K he, ← measure_inter_add_sdiff (μ := ρ) K he,
    inter_eq_self_of_subset_right hEK, add_right_comm]
  exact add_le_add gain (Measure.le_iff'.mp h _)

def liftField (z : X → ℝ) : FieldOn X := fun x => ↑(z x)

def perturb (u : FieldOn X) (t : ℝ) (z : X → ℝ) : FieldOn X :=
  fun x => u x + ↑(t * z x)

def gapSet (u v : FieldOn X) (t : ℝ) : Set X := {x | v x < u x + ↑(-t)}

/-- Suprema are taken over real-valued tests because admissible tests lie in [-1,0]. -/
def capacity (M : FieldOn X → Measure X) (tests : Set (X → ℝ)) (E : Set X) : ℝ≥0∞ :=
  ⨆ z : tests, M (liftField z.val) E

theorem capacity_mono {M : FieldOn X → Measure X} {tests : Set (X → ℝ)}
    {E F : Set X} (h : E ⊆ F) : capacity M tests E ≤ capacity M tests F :=
  iSup_mono fun _ => measure_mono h

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

/-- Needed on each strict branch, independently of what happens at ties. -/
def BranchLocality (M : FieldOn X → Measure X) (w v : FieldOn X) : Prop :=
  ∀ E : Set X, MeasurableSet E → E ⊆ {x | v x < w x} → M (w ⊔ v) E = M w E

/-- Hypotheses for a single ordered pair in Proposition 5.2. -/
structure TestInputs (k : ℕ) (M : FieldOn X → Measure X) (tests : Set (X → ℝ))
    (u v : FieldOn X) : Prop where
  measU : Measurable u
  measV : Measurable v
  range : ∀ z ∈ tests, ∀ x, z x ∈ Icc (-1 : ℝ) 0
  superadd : ∀ z ∈ tests, ∀ t : ℝ, 0 < t →
    M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)
  locality : ∀ z ∈ tests, ∀ t : ℝ, 0 < t → BranchLocality M (perturb u t z) v
  maxData : ∀ z ∈ tests, ∀ t : ℝ, 0 < t →
    Nonempty (MaximumInput k M (perturb u t z) v (M v ⊓ M u))
  massOrder : ∀ z ∈ tests, ∀ t : ℝ, 0 < t → M (perturb u t z ⊔ v) univ ≤ M v univ

variable {k : ℕ} {M : FieldOn X → Measure X} {tests : Set (X → ℝ)} {u v : FieldOn X}

/-- Proposition 5.2, conditional on the input data above. -/
theorem quantitative_comparison [IsFiniteMeasure (M v)]
    (D : TestInputs k M tests u v) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ k * capacity M tests (gapSet u v t) ≤ (M v - M u) univ := by
  let ν := M v ⊓ M u
  have hν : ν ≤ M v := inf_le_left
  have hνu : ν ≤ M u := inf_le_right
  let _ := isFiniteMeasure_of_le (M v) hν
  let E := gapSet u v t
  have hE : MeasurableSet E := measurableSet_lt D.measV (D.measU.add measurable_const)
  unfold capacity
  rw [ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨z, hz⟩
  obtain ⟨mx⟩ := D.maxData z hz t ht
  have lower := D.superadd z hz t ht
  have hmax := maximum_of_inputs mx
    (hνu.trans ((Measure.le_add_right le_rfl).trans lower)) hν
  have sub : E ⊆ {x | v x < perturb u t z x} := by
    intro x hx
    have hs : -t ≤ t * z x := by nlinarith [(D.range z hz x).1]
    exact lt_of_lt_of_le (show v x < u x + ↑(-t) from hx)
      (add_le_add_right (EReal.coe_le_coe hs) _)
  have extra : ν E + ENNReal.ofReal t ^ k * M (liftField z) E ≤ M (perturb u t z ⊔ v) E := by
    rw [D.locality z hz t ht E hE sub]
    exact (add_le_add_left (Measure.le_iff'.mp hνu E) _).trans
      (Measure.le_iff'.mp lower E)
  have total := (gain_on_subset hmax hE (subset_univ E) extra).trans (D.massOrder z hz t ht)
  exact (ENNReal.le_sub_of_add_le_left (measure_ne_top ν univ) total).trans
    (mass_defect (M v) (M u))

/-- A single strictly convex quadratic test suffices to detect null sets. -/
def DetectsVolume (M : FieldOn X → Measure X) (tests : Set (X → ℝ)) (dx : Measure X) : Prop :=
  ∃ z ∈ tests, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • dx ≤ M (liftField z)

theorem weak_comparison {dx : Measure X} [IsFiniteMeasure (M v)]
    (D : TestInputs k M tests u v) (detect : DetectsVolume M tests dx)
    (finiteAbove : ∀ x, u x ≠ ⊤)
    (representatives : (∀ᵐ x ∂dx, u x ≤ v x) → u ≤ v)
    (order : M v ≤ M u) : u ≤ v := by
  obtain ⟨z, hz, c, hc, hvol⟩ := detect
  have null (i : ℕ) : dx (gapSet u v (stepSize i)) = 0 := by
    have q := quantitative_comparison D (stepSize_pos i)
    rw [Measure.sub_eq_zero_of_le order, zero_apply] at q
    have cz := eq_zero_of_ne_zero_of_mul_left_eq_zero
      (pow_ne_zero k (ENNReal.ofReal_pos.mpr (stepSize_pos i)).ne') (nonpos_iff_eq_zero.mp q)
    have bound := (Measure.le_iff'.mp hvol _).trans
      (le_iSup (fun w : tests => M (liftField w.val) (gapSet u v (stepSize i))) ⟨z, hz⟩)
    change c * dx _ ≤ capacity M tests _ at bound
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero hc (nonpos_iff_eq_zero.mp (bound.trans_eq cz))
  apply representatives
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null null)
  intro x hx
  exact mem_iUnion.mpr (shift_exists (finiteAbove x) (lt_of_not_ge hx))

/-- Inputs about the strict quadratic perturbations in Corollary 1.2.
The set K i is a compact neighborhood of the perturbation region. -/
structure CollarInputs (k : ℕ) (M : FieldOn X → Measure X) (dx : Measure X)
    (u v : FieldOn X) where
  w : ℕ → FieldOn X
  K : ℕ → Set X
  c : ℕ → ℝ≥0∞
  positive : ∀ i, c i ≠ 0
  measurable : ∀ i, MeasurableSet {x | v x < w i x}
  limit : ∀ x, Tendsto (fun i => w i x) atTop (𝓝 (u x))
  support : ∀ i, {x | v x < w i x} ⊆ K i
  finiteMass : ∀ i, M v (K i) ≠ ∞
  balance : ∀ i, M (w i ⊔ v) (K i) = M v (K i)
  strict : ∀ i, M u + c i • dx ≤ M (w i)
  locality : ∀ i, BranchLocality M (w i) v
  maxData : ∀ i, MaximumInput k M (w i) v (M v)

theorem collar_comparison {dx : Measure X} (D : CollarInputs k M dx u v)
    (representatives : (∀ᵐ x ∂dx, u x ≤ v x) → u ≤ v)
    (order : M v ≤ M u) : u ≤ v := by
  have step (i : ℕ) : ∀ᵐ x ∂dx, D.w i x ≤ v x := by
    let E := {x | v x < D.w i x}
    have h := maximum_of_inputs (D.maxData i)
      (order.trans ((Measure.le_add_right le_rfl).trans (D.strict i))) le_rfl
    have extra : M v E + D.c i * dx E ≤ M (D.w i ⊔ v) E := by
      rw [D.locality i E (D.measurable i) Subset.rfl]
      exact (add_le_add_left (Measure.le_iff'.mp order E) _).trans (Measure.le_iff'.mp (D.strict i) E)
    have gain := gain_on_subset h (D.measurable i) (D.support i) extra
    rw [D.balance i] at gain
    have null : dx E = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero (D.positive i)
      (nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left (D.finiteMass i)
        (gain.trans_eq (add_zero _).symm)))
    exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun _ hx => le_of_not_gt hx
  exact representatives ((ae_all_iff.mpr step).mono fun x hx =>
    le_of_tendsto (D.limit x) (Eventually.of_forall hx))

end Hessian
