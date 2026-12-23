import Hessian.PoleLimit
import Hessian.TensorTrace

/-! The arguments in Sections 3–5 in a single Euclidean space. The classical
inputs concern individual functions and the local
Hessian calculus. In particular, proportionality and the existence of
a nonzero common tangent are conclusions of the proof. -/
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace Hessian.Conditional
open ClassicalBounds Zoom Rescaling Tangent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ (Unit ⊕ ι)
local notation "N" => Fintype.card (Unit ⊕ ι)
variable {k : ℕ} {A : ((Space ι) → ℝ) → Prop} {P : ((Space ι) → ℝ) → Set (Space ι)}
    {μ : ((Space ι) → ℝ) → Measure (Space ι)}

/-- Single-function regularization. Agreement with the real representative
is required volume-a.e. Convergence to minus infinity must hold at every
pole of the upper semicontinuous representative. -/
def Regularization (k : ℕ) (A : ((Space ι) → ℝ) → Prop) (P : ((Space ι) → ℝ) → Set (Space ι)) : Prop :=
  ∀ {f}, A f → Measurable f → (∀ᵐ x ∂volume, f x < 0) →
    LocallyIntegrable f volume ∧ ∃ u : ℕ → (Space ι) → ℝ, (∀ m, good k (u m)) ∧ Antitone u ∧
    (∀ᵐ x ∂volume, Tendsto (fun m => u m x) atTop (𝓝 (f x))) ∧
    ∀ x ∈ P f, Tendsto (fun m => u m x) atTop atBot

variable (h : Estimates ι k) (hk : 2 ≤ k)
    (hm : MeasureLaw ι k μ) (reg : Regularization k A P)

include h hk hm reg in
/-- Lemma 3.1 for volume representatives. The hypothesis on the support
uses the union of the two pole sets. -/
theorem rigidity (hdim : 2*k ≤ N) : Zoom.Rigidity volume A μ P := by
  intro f g hf hg mf mg nf ng hc
  obtain ⟨if',u,hu,au,fu,pu⟩ := reg hf mf nf
  obtain ⟨ig',v,hv,av',gv,pv⟩ := reg hg mg ng
  let B : Pair ι k := {
    u := u, v := v, U := f, V := g, hu := hu, hv := hv
    anti := fun _ _ hab x => add_le_add (au hab x) (av' hab x)
    lim := by
      filter_upwards [nf,ng,fu,gv] with x hx hy h1 h2
      exact ⟨hx,hy,h1,h2⟩
    localInt := fun R _ => (if'.add ig').integrableOn_isCompact (isCompact_closedBall 0 R) }
  apply B.proportional h hk hdim (fun _ hj hjk => Newton.provedLaws h.dimension hj hjk) hm mf mg
  have hae : ∀ᵐ x ∂μ (mix f g), x ∈ P f ∪ P g := ae_iff.mpr hc
  filter_upwards [hae] with x hx
  change Tendsto (fun m => u m x + v m x) atTop atBot
  apply tendsto_atBot.mpr
  intro b
  rcases hx with hx|hx
  · exact ((tendsto_atBot.mp (pu x hx)) b).mono fun i hi =>
      (add_le_of_nonpos_right ((hv i).2.1 x).le).trans hi
  · exact ((tendsto_atBot.mp (pv x hx)) b).mono fun i hi =>
      (add_le_of_nonpos_left ((hu i).2.1 x).le).trans hi

variable {G : (Space ι) → ℝ → ((Space ι) → ℝ) → Measure (Space ι) → Prop}
    (T : Zoom.Theory volume k A μ G) (L : Liouville.Euclidean.BallInputs k μ A)
    (E : Zoom.Entire volume k A μ P)
    {u v : (Space ι) → ℝ} {τ σ ξ ν ζ : Measure (Space ι)} {ρ : ℕ → Measure (Space ι)} {S : Set (Space ι)}
    [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure ξ] [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (patch : Patch volume G u v τ σ ξ ρ S) (hS : MeasurableSet S) (hu : ν ≤ τ) (hv : ν ≤ σ)

include h hk hm reg T L E patch hS hu hv in
/-- At most one multiplier can fail the sharp estimate (4.10) at a given
common pole outside a single null set. -/
theorem sharp :
    ∀ᵐ x ∂ν.restrict S, Set.Subsingleton
      {i | density (ρ i) ν x < min (density τ ν x) (multiplier i ^ k * density σ ν x)} :=
  Zoom.sharp T ⟨(L.toTheory (by omega) h.mixed).on_unit⟩ E (rigidity h hk hm reg (by simpa using T.range)) patch hS hu hv

include h hk hm reg T L E patch hS hu hv in
/-- Local conclusion of Theorem 1.1. -/
theorem maximum (hupper : UpperOnCompacts ρ ζ) (away : ν.restrict Sᶜ ≤ ζ) : ν ≤ ζ :=
  Zoom.local_maximum T ⟨(L.toTheory (by omega) h.mixed).on_unit⟩ E (rigidity h hk hm reg (by simpa using T.range))
    patch hS hu hv hupper away

end Hessian.Conditional
