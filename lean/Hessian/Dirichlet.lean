import Hessian.Model

/-! Reduction of the Dirichlet assertions to the specific open formalization
obligations. No field below asserts either maximum domination or uniqueness. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω} {u v : FieldOn Ω}

structure Calculus (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  graph : ∀ {u}, Phi k u → HasHessian k u (M u)
  continuity : ∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
    LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u)
  reps : ∀ {u v}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v
  shift : ∀ {u}, Phi k u → ∀ i, Phi k (shifted u i) ∧ M (shifted u i) = M u
  approxShift : ∀ {u v}, Phi k u → Phi k v →
    LocalL1 (dx Ω) (fun i => u ⊔ shifted v i) (u ⊔ v)
  localEq : ∀ {u v}, Phi k u → Phi k v → BranchLocality M u v
  addTest : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
    ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
    M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)
  balance : ∀ {u v}, Phi k u → Phi k v → ∀ K, IsCompact K →
    (∀ x ∉ K, u x = v x) → M u K = M v K

/-- The data for Fatou recovery on the common poles. The full construction
from Euclidean rescalings is given in the domain argument. -/
def PoleConstruction (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop :=
  ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v → ν ≤ M u → ν ≤ M v →
    ν.InnerRegular ∧ Nonempty (PoleData k ν (M (u ⊔ v)) (poles u v))

theorem strictRestriction {w z : FieldOn Ω} (hw : Phi k w) (hz : Phi k z)
    (loc : BranchLocality M w z) : (M w).restrict {x | z x < w x} ≤ M (w ⊔ z) := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.restrict_apply hE, ← loc _
    (hE.inter (measurableSet_lt hz.upper.measurable hw.upper.measurable)) inter_subset_right]
  exact measure_mono inter_subset_left

theorem maximumInputs (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (hu : Phi k u) (hv : Phi k v) {ν : Measure Ω} (a : ν ≤ M u) (b : ν ≤ M v) :
    Nonempty (MaximumInput k M u v ν) := by
  obtain ⟨reg, ⟨D⟩⟩ := P hu hv a b
  refine ⟨⟨reg, hu.upper.measurable, hv.upper.measurable, hu.noTop, hv.noTop,
    (C.continuity (fun i => hu.maximum (C.shift hv i).1)
      (hu.maximum hv) (C.approxShift hu hv)).1, ?_, ?_, D⟩⟩
  · intro i
    exact strictRestriction hu (C.shift hv i).1 (C.localEq hu (C.shift hv i).1)
  · intro i
    have h := strictRestriction (C.shift hv i).1 hu (C.localEq (C.shift hv i).1 hu)
    rw [(C.shift hv i).2, sup_comm] at h
    exact h

/-- Theorem 1.2, conditional on the two stated inputs. -/
theorem maximum (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (hu : Phi k u) (hv : Phi k v) {ν : Measure Ω} (a : ν ≤ M u) (b : ν ≤ M v) :
    ν ≤ M (u ⊔ v) := by
  obtain ⟨D⟩ := maximumInputs C P hu hv a b
  exact maximum_of_inputs D a b

/-- A strictly convex quadratic below -1 is sufficient in Theorem 1.1. -/
def StrictTest (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop :=
  ∃ q : Ω → ℝ, Phi k (liftField q) ∧ (∀ x, q x ≤ -1) ∧
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c • dx Ω ≤ M (liftField q)

def CollarOrder (u v : FieldOn Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x in cocompact Ω, u x ≤ v x + ↑δ

theorem zeroTrace_collar (hu : ZeroTrace u) (hv : ZeroTrace v) : CollarOrder u v := by
  intro δ hd
  have hp : (0 : EReal) < ↑(δ/2) := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; positivity
  have hn : (↑(-(δ/2)) : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  filter_upwards [Tendsto.eventually_lt_const hp hu, Tendsto.eventually_const_lt hn hv]
    with x hx hy
  have hr : (↑(δ/2) : EReal) = ↑(-(δ/2) : ℝ) + (↑δ : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  exact hx.le.trans (hr.le.trans (add_le_add_left hy.le _))

theorem compare_collar (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (Q : StrictTest k Ω M) (hu : Phi k u) (hv : Phi k v)
    (collar : CollarOrder u v) (order : M v ≤ M u) : u ≤ v := by
  obtain ⟨q, hq, hqn, c, hc, hdom⟩ := Q
  let w := fun i => perturb u (stepSize i) q
  have hw (i : ℕ) : Phi k (w i) := (C.addTest hu hq _ (stepSize_pos i)).1
  have hs (i : ℕ) : M u + (ENNReal.ofReal (stepSize i) ^ k * c) • dx Ω ≤ M (w i) := by
    apply le_trans _ (C.addTest hu hq _ (stepSize_pos i)).2
    rw [← smul_smul]
    apply add_le_add_right
    apply Measure.le_iff.mpr
    intro E _
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff'.mp hdom E) _
  have hsup (i : ℕ) : ∃ K : Set Ω, IsCompact K ∧ {x | v x < w i x} ⊆ K := by
    obtain ⟨K, hk, bound⟩ := mem_cocompact.mp (collar _ (stepSize_pos i))
    refine ⟨K, hk, ?_⟩
    intro x hx
    by_contra hn
    have hlin : stepSize i + stepSize i * q x ≤ 0 := by nlinarith [hqn x, stepSize_pos i]
    have hcomp : w i x ≤ v x := by
      calc
        w i x ≤ (v x + ↑(stepSize i)) + ↑(stepSize i * q x) := add_le_add_left (bound hn) _
        _ ≤ v x := by
          rw [add_assoc, ← EReal.coe_add]
          exact (add_le_add_right (EReal.coe_nonpos.mpr hlin) _).trans_eq (add_zero _)
    exact hcomp.not_gt hx
  choose K hK sub using hsup
  have hlim (x : Ω) : Tendsto (fun i => w i x) atTop (𝓝 (u x)) := by
    change Tendsto (fun i => u x + (↑(stepSize i * q x) : EReal)) atTop (𝓝 (u x))
    generalize he : u x = b
    cases b using EReal.rec with
    | bot => simp
    | top => exact (hu.noTop x he).elim
    | coe y =>
      simp only [← EReal.coe_add]
      apply EReal.tendsto_coe.mpr
      have h0 : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.mul_const (q x)).const_add y
  have hi (i : ℕ) := maximumInputs C P (hw i) hv
    (order.trans ((Measure.le_add_right le_rfl).trans (hs i))) le_rfl
  let _ := (C.graph hv).radon.1
  refine collar_comparison (k := k) (M := M) (dx := dx Ω)
    ⟨w, K, fun i => ENNReal.ofReal (stepSize i) ^ k * c,
    fun i => mul_ne_zero (pow_ne_zero k (ENNReal.ofReal_pos.mpr (stepSize_pos i)).ne') hc,
    fun i => measurableSet_lt hv.upper.measurable (hw i).upper.measurable,
    hlim, sub, fun i => (hK i).measure_lt_top.ne, ?_, hs, fun i => C.localEq (hw i) hv,
    fun i => Classical.choice (hi i)⟩ (C.reps hu hv) order
  intro i
  apply C.balance ((hw i).maximum hv) hv _ (hK i)
  intro x hx
  exact sup_eq_right.mpr (le_of_not_gt fun h => hx (sub i h))

theorem unique_zero_trace (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (Q : StrictTest k Ω M) (hu : Phi k u) (hv : Phi k v)
    (zu : ZeroTrace u) (zv : ZeroTrace v) (same : M u = M v) : u = v :=
  le_antisymm (compare_collar C P Q hu hv (zeroTrace_collar zu zv) same.ge)
    (compare_collar C P Q hv hu (zeroTrace_collar zv zu) same.le)

/-- Precisely the boundary facts used for the reduction to Proposition 5.3.
The order assertion here is a statement about total masses only. -/
structure BoundaryLaws (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  detect : DetectsVolume M (admissibleTests k Ω) (dx Ω)
  sign : ∀ {u}, BoundaryClass k M u → u ≤ 0
  upward : ∀ {u v}, BoundaryClass k M v → Phi k u → v ≤ u → u ≤ 0 →
    BoundaryClass k M u ∧ M u univ ≤ M v univ

theorem boundary_finite (C : Calculus k Ω M) (h : BoundaryClass k M u) :
    IsFiniteMeasure (M u) := by
  obtain ⟨hu, w, hw, hl, d, hd, hdw⟩ := h
  have low := (C.continuity (fun i => (hw i).1) hu hl).2 _ isOpen_univ
  apply (isFiniteMeasure_iff _).mpr
  have upper : limsup (fun i => M (w i) univ) atTop ≤ d := by
    simpa using (limsup_le_limsup (f := atTop) (u := fun i => M (w i) univ) (v := fun _ => d)
      (Eventually.of_forall hdw))
  exact ((low.trans liminf_le_limsup).trans upper).trans_lt (lt_top_iff_ne_top.mpr hd)

theorem testInputs (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k M v) :
    TestInputs k M (admissibleTests k Ω) u v := by
  refine ⟨hu.upper.measurable, hv.1.upper.measurable, fun _ hz => hz.2,
    fun _ hz t ht => (C.addTest hu hz.1 t ht).2,
    fun _ hz t ht => C.localEq (C.addTest hu hz.1 t ht).1 hv.1, ?_, ?_⟩
  · intro z hz t ht
    obtain ⟨ha, hle⟩ := C.addTest hu hz.1 t ht
    exact maximumInputs C P ha hv.1 (inf_le_right.trans
      ((Measure.le_add_right le_rfl).trans hle)) inf_le_left
  · intro z hz t ht
    apply (B.upward hv ((C.addTest hu hz.1 t ht).1.maximum hv.1) le_sup_right
      (sup_le _ (B.sign hv))).2
    intro x
    have htz : t * z x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (hz.2 x).2
    exact (add_le_add (hu0 x) (EReal.coe_nonpos.mpr htz)).trans_eq (add_zero _)

/-- Uniqueness in the class (1.4) of Theorem 1.4(ii), conditional on the three declared inputs. -/
theorem unique_boundary (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (hu : BoundaryClass k M u) (hv : BoundaryClass k M v)
    (same : M u = M v) : u = v := by
  let _ := boundary_finite C hu
  let _ := boundary_finite C hv
  exact le_antisymm
    (weak_comparison (testInputs C P B hu.1 (B.sign hu) hv) B.detect hu.1.noTop
      (C.reps hu.1 hv.1) same.ge)
    (weak_comparison (testInputs C P B hv.1 (B.sign hv) hu) B.detect hv.1.noTop
      (C.reps hv.1 hu.1) same.le)

/-- In terms of the approximation graph itself, the order of the two
quantifiers in the uniqueness question is now explicit. -/
theorem dirichlet_uniqueness (hΩ : IsOpen Ω) (C : Calculus k Ω M)
    (P : PoleConstruction k Ω M) (Q : StrictTest k Ω M)
    {μ : Measure Ω} (hu : HasHessian k u μ) (hv : HasHessian k v μ)
    (zu : ZeroTrace u) (zv : ZeroTrace v) : u = v :=
  unique_zero_trace C P Q hu.admissible hv.admissible zu zv
    (((C.graph hu.admissible).unique hΩ hu).trans ((C.graph hv.admissible).unique hΩ hv).symm)

end Hessian
