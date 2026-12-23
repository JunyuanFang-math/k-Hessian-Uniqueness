import Hessian.Integration
import Hessian.Manuscript
import Hessian.TW2Graph
import Hessian.ApproxOrder
import Hessian.ApproxLocalization

/-! Results for the original domain and chart inputs, with the two local
integration statements derived from the Hessian measure graph. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Domain.Inputs ι k}

/-- Remaining local assumptions on Ω. -/
structure Background (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  locality : Locality.Background k Ω M
  graph : ∀ {u}, Phi k u → HasHessian k u (M u)
  addition : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
    ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
    M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)

/-- Local weak continuity on the original domain follows from the graph. -/
theorem Background.continuity (B : Background k Ω M) (hΩ : IsOpen Ω)
    {v : ℕ → FieldOn Ω} {u : FieldOn Ω} (hv : ∀ i, Phi k (v i)) (hu : Phi k u)
    (hl : LocalL1 (dx Ω) v u) : LocalWeak (fun i => M (v i)) (M u) :=
  HasHessian.localWeak hΩ (fun i => B.graph (hv i)) (B.graph hu) hl

variable (hk : 2 ≤ k) (J : Domain.Chart I Ω) (B : Background k Ω M)
    {u v : FieldOn Ω} {μ ν : Measure Ω}

include hk J B in
/-- Either proof of representative order can be used with the integration laws. -/
theorem inputs_of_reps (hΩ : IsOpen Ω)
    (hr : ∀ {u v : FieldOn Ω}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v) :
    Manuscript.LocalLaws k Ω M ∧ Boundary.WeightedOrder k Ω M := by
  have hn := Manuscript.dimension J
  exact Integration.laws (by omega) (by omega) hΩ B.graph B.locality (B.continuity hΩ)
    hr B.addition

include hk J B in
/-- The heat comparison argument recovers pointwise order directly from Phi. -/
theorem inputs (hΩ : IsOpen Ω) : Manuscript.LocalLaws k Ω M ∧ Boundary.WeightedOrder k Ω M :=
  inputs_of_reps hk J B hΩ (Approx.representatives (by omega) hΩ)

include hk J B in
/-- Theorem 1.1. The input ν may charge the common pole set. -/
theorem maximum (hΩ : IsOpen Ω) (hu : Phi k u) (hv : Phi k v) (a : ν ≤ M u) (b : ν ≤ M v) :
    ν ≤ M (u ⊔ v) :=
  Manuscript.maximum hk J (inputs hk J B hΩ).1 hΩ hu hv a b

include hk J B in
theorem comparison (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : Phi k u) (hv : Phi k v) (hc : CollarOrder u v) (ho : M v ≤ M u) : u ≤ v :=
  Manuscript.comparison hk J (inputs hk J B hΩ).1 hΩ hb hu hv hc ho

include hk J B in
theorem dirichlet (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : HasHessian k u μ) (hv : HasHessian k v μ)
    (zu : ZeroTrace u) (zv : ZeroTrace v) : u = v :=
  Manuscript.dirichlet hk J (inputs hk J B hΩ).1 hΩ hb hu hv zu zv

variable (hΩ : Hyperconvex k Ω)

include hk J B hΩ in
theorem laws : BoundaryLaws k Ω M := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.laws hk J L W hΩ

include hk J B hΩ in
theorem weak_order (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k M v)
    (ho : M v ≤ M u) : u ≤ v := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.weak_order hk J L W hΩ hu hu0 hv ho

include hk J B hΩ in
theorem unique (hu : BoundaryClass k M u) (hv : BoundaryClass k M v) (he : M u = M v) :
    u = v := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.unique hk J L W hΩ hu hv he

include hk J hΩ in
/-- The locality input can be constructed from the measure graphs on the
interior patches and the weighted convergence law there. -/
theorem unique_of_patches (hp : Locality.PatchMeasures k Ω)
    (hg : ∀ {f}, Phi k f → HasHessian k f (M f))
    (ha : ∀ {f : FieldOn Ω} {z : Ω → ℝ}, Phi k f → Phi k (liftField z) →
      ∀ t : ℝ, 0 < t → Phi k (perturb f t z) ∧
      M f + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb f t z))
    (hu : BoundaryClass k M u) (hv : BoundaryClass k M v) (he : M u = M v) : u = v := by
  have hn := Manuscript.dimension J
  have hl := Locality.background_of_patches (by omega : 1 ≤ k) (by omega) hΩ.1 hg hp
  exact unique hk J ⟨hl,hg,ha⟩ hΩ hu hv he

include hk J B hΩ in
theorem existence (hμ : Radon μ) (D : ExhaustionData k Ω M μ) :
    ∃! u, BoundaryClass k M u ∧ M u = μ := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.existence hk J L W hΩ hμ D

include hk J B hΩ in
theorem stability (hc : ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k M (s i)) →
      MassBound (fun i => M (s i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Phi k v ∧ v ≤ 0 ∧ LocalL1 (dx Ω) (s ∘ φ) v)
    (hm : HasMajorants k Ω M)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, BoundaryClass k M (s i)) (hu : BoundaryClass k M u)
    (hb : MassBound (fun i => M (s i))) (hl : LocalWeak (fun i => M (s i)) (M u)) :
    GlobalL1 (dx Ω) s u := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.stability hk J L W hΩ hc hm hs hu hb hl

include hk J B hΩ in
/-- Proposition 5.3 for the specified diffuse and singular parts. -/
theorem truncations {d s : Measure Ω} [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k M d s) (hu : Phi k u) (hu0 : u ≤ 0) :
    (BoundaryClass k M u ∧ M u = d + s) ↔ Truncated k M u d s := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.truncations hk J L W hΩ dec hu hu0

include hk J B hΩ in
theorem unique_truncated {d s : Measure Ω} [IsFiniteMeasure d] [IsFiniteMeasure s]
    (dec : Decomposes k M d s) (hu : Phi k u) (hv : Phi k v) (hu0 : u ≤ 0) (hv0 : v ≤ 0)
    (a : Truncated k M u d s) (b : Truncated k M v d s) : u = v := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.unique_truncated hk J L W hΩ dec hu hv hu0 hv0 a b

include hk J B hΩ in
theorem capacity_limit (hu : BoundaryClass k M u) (hs : ∀ x, u x < 0) :
    Tendsto (scaledCap k M u) (𝓝[>] 0) (𝓝 (M u univ)) := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.capacity_limit hk J L W hΩ hu hs

include hk J B hΩ in
theorem quantitative (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k M v)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ k * cap k M (gapSet u v t) ≤ (M v - M u) univ := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.quantitative hk J L W hΩ hu hu0 hv ht

include hk J B hΩ in
theorem capacity_converse {r : Ω → ℝ} (hr : ExhaustionFunction k r)
    (hf : IsFiniteMeasure (M (liftField r))) (hu : Phi k u) (hs : ∀ x, u x < 0)
    (h : liminf (scaledCap k M u) (𝓝[>] 0) < ∞) : BoundaryClass k M u := by
  obtain ⟨L, W⟩ := inputs hk J B hΩ.1
  exact Manuscript.capacity_converse hk J L W hΩ hr hf hu hs h

end Hessian.Verified
