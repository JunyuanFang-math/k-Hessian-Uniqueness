import Hessian.Domain
import Hessian.LocalLaws

/-! Conditional verification of the main results. The data in Domain.Inputs
and Domain.Chart concern the underlying Hessian theory and coordinate
identifications. The hypotheses listed below are the laws used on Ω. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Manuscript
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Domain.Inputs ι k}

variable (hk : 2 ≤ k) (J : Domain.Chart I Ω) (L : LocalLaws k Ω M)
    {u v : FieldOn Ω} {μ ν : Measure Ω}

include L in
theorem LocalLaws.calculus (hΩ : IsOpen Ω) : Calculus k Ω M :=
  Locality.calculus L.locality hΩ L.graph L.continuity L.reps L.addition L.balance

include J in
theorem dimension : 2*k ≤ n := by
  rw [← J.dim]
  simpa using I.limit.range

include hk J L in
/-- Theorem 1.1. The input ν may charge the common pole set. -/
theorem maximum (hΩ : IsOpen Ω) (hu : Phi k u) (hv : Phi k v) (a : ν ≤ M u) (b : ν ≤ M v) :
    ν ≤ M (u ⊔ v) :=
  Domain.maximum hk J (L.calculus hΩ) hu hv hΩ a b

include hk J L in
theorem comparison (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : Phi k u) (hv : Phi k v) (hc : CollarOrder u v) (ho : M v ≤ M u) : u ≤ v := by
  have C := L.calculus hΩ
  have hn := dimension J
  exact compare_collar C (Domain.construct hk J C hΩ)
    (Quadratic.tests hΩ hb (by omega) C).1 hu hv hc ho

include hk J L in
theorem dirichlet (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : HasHessian k u μ) (hv : HasHessian k v μ)
    (zu : ZeroTrace u) (zv : ZeroTrace v) : u = v := by
  have C := L.calculus hΩ
  have hn := dimension J
  exact Domain.uniqueness hk J C hΩ (Quadratic.tests hΩ hb (by omega) C).1 hu hv zu zv

variable (W : Boundary.WeightedOrder k Ω M) (hΩ : Hyperconvex k Ω)

include hk J L W hΩ in
theorem laws : BoundaryLaws k Ω M := by
  have C := L.calculus hΩ.1
  have hn := dimension J
  exact Boundary.laws C (Domain.construct hk J C hΩ.1) hΩ (by omega) (by omega) W

include hk J L W hΩ in
theorem weak_order (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k M v)
    (ho : M v ≤ M u) : u ≤ v := by
  let _ := boundary_finite (L.calculus hΩ.1) hv
  have C := L.calculus hΩ.1
  have B := laws hk J L W hΩ
  exact weak_comparison (testInputs C (Domain.construct hk J C hΩ.1) B hu hu0 hv)
    B.detect hu.noTop (L.reps hu hv.1) ho

include hk J L W hΩ in
theorem unique (hu : BoundaryClass k M u) (hv : BoundaryClass k M v) (he : M u = M v) :
    u = v :=
  Domain.boundary hk J (L.calculus hΩ.1) hΩ.1 (laws hk J L W hΩ) hu hv he

include hk J L W hΩ in
theorem existence (hμ : Radon μ) (D : ExhaustionData k Ω M μ) :
    ∃! u, BoundaryClass k M u ∧ M u = μ :=
  existence_unique (L.calculus hΩ.1) (Domain.construct hk J (L.calculus hΩ.1) hΩ.1)
    (laws hk J L W hΩ) hΩ hμ D

include hk J L W hΩ in
theorem stability (hc : ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k M (s i)) →
      MassBound (fun i => M (s i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Phi k v ∧ v ≤ 0 ∧ LocalL1 (dx Ω) (s ∘ φ) v)
    (hm : HasMajorants k Ω M)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, BoundaryClass k M (s i)) (hu : BoundaryClass k M u)
    (hb : MassBound (fun i => M (s i))) (hl : LocalWeak (fun i => M (s i)) (M u)) :
    GlobalL1 (dx Ω) s u :=
  stability_of_majorants (L.calculus hΩ.1) (Domain.construct hk J (L.calculus hΩ.1) hΩ.1)
    (laws hk J L W hΩ) hΩ hc hm hs hu hb hl

include hk J L W hΩ in
/-- Proposition 5.3 for the specified diffuse and singular parts. -/
theorem truncations {d s : Measure Ω} [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k M d s) (hu : Phi k u) (hu0 : u ≤ 0) :
    (BoundaryClass k M u ∧ M u = d + s) ↔ Truncated k M u d s := by
  let _ := hΩ.1.locallyCompactSpace
  have C := L.calculus hΩ.1
  exact truncation_iff C (Domain.construct hk J C hΩ.1) (laws hk J L W hΩ)
    (Homogeneity.laws hΩ.1 C (by omega)) hΩ (by omega) (Locality.radon_of_compact _) dec hu hu0

include hk J L W hΩ in
theorem unique_truncated {d s : Measure Ω} [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k M d s) (hu : Phi k u) (hv : Phi k v) (hu0 : u ≤ 0) (hv0 : v ≤ 0)
    (a : Truncated k M u d s) (b : Truncated k M v d s) : u = v := by
  obtain ⟨bu,eu⟩ := (truncations hk J L W hΩ dec hu hu0).mpr a
  obtain ⟨bv,ev⟩ := (truncations hk J L W hΩ dec hv hv0).mpr b
  exact unique hk J L W hΩ bu bv (eu.trans ev.symm)

include hk J L W hΩ in
theorem capacity_limit (hu : BoundaryClass k M u) (hs : ∀ x, u x < 0) :
    Tendsto (scaledCap k M u) (𝓝[>] 0) (𝓝 (M u univ)) :=
  scaledCap_limit (L.calculus hΩ.1) (Domain.construct hk J (L.calculus hΩ.1) hΩ.1)
    (laws hk J L W hΩ) (Homogeneity.laws hΩ.1 (L.calculus hΩ.1) (by omega)) hΩ hu hs


include hk J L W hΩ in
theorem quantitative (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k M v)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ k * cap k M (gapSet u v t) ≤ (M v - M u) univ := by
  have C := L.calculus hΩ.1
  let _ := boundary_finite C hv
  exact quantitative_comparison
    (testInputs C (Domain.construct hk J C hΩ.1) (laws hk J L W hΩ) hu hu0 hv) ht

include hk J L W hΩ in
theorem capacity_converse {r : Ω → ℝ} (hr : ExhaustionFunction k r)
    (hf : IsFiniteMeasure (M (liftField r))) (hu : Phi k u) (hs : ∀ x, u x < 0)
    (h : liminf (scaledCap k M u) (𝓝[>] 0) < ∞) : BoundaryClass k M u :=
  boundary_of_scaledCap (L.calculus hΩ.1) (Domain.construct hk J (L.calculus hΩ.1) hΩ.1)
    (laws hk J L W hΩ) (Homogeneity.laws hΩ.1 (L.calculus hΩ.1) (by omega)) hΩ hr hf hu hs h

end Hessian.Manuscript
