import Hessian.Comparison
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Concrete objects corresponding to Sections 1 and 2. The condition on the
measure is a graph condition. Existence of this measure is a separate theorem
of Trudinger and Wang and is not built into these definitions. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian

section Limits
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

def Radon (μ : Measure X) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ μ.InnerRegular ∧ μ.OuterRegular

/-- Portmanteau form of local weak convergence for positive Radon measures. -/
def LocalWeak (ρ : ℕ → Measure X) (μ : Measure X) : Prop :=
  UpperOnCompacts ρ μ ∧ ∀ U, IsOpen U → μ U ≤ liminf (fun i => ρ i U) atTop

theorem LocalWeak.subsequence {ρ : ℕ → Measure X} {μ : Measure X}
    (h : LocalWeak ρ μ) {s : ℕ → ℕ} (hs : StrictMono s) : LocalWeak (ρ ∘ s) μ := by
  constructor
  · intro K hK
    exact (limsup_le_iff).mpr fun a ha => hs.tendsto_atTop.eventually
      (((limsup_le_iff).mp (h.1 K hK)) a ha)
  · intro U hU
    exact (le_liminf_iff).mpr fun a ha => hs.tendsto_atTop.eventually
      (((le_liminf_iff).mp (h.2 U hU)) a ha)

theorem LocalWeak.le [LocallyCompactSpace X] {ρ : ℕ → Measure X} {μ ν : Measure X}
    (a : LocalWeak ρ μ) (b : LocalWeak ρ ν) (hμ : Radon μ) (hν : Radon ν) : μ ≤ ν := by
  let _ := hμ.2.1
  let _ := hν.2.2
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact μ, s.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  obtain ⟨L, hL, hin, hout⟩ := exists_compact_between hK hU (hKs.trans hsU)
  calc
    μ K ≤ μ (interior L) := measure_mono hin
    _ ≤ liminf (fun j => ρ j (interior L)) atTop := a.2 _ isOpen_interior
    _ ≤ liminf (fun j => ρ j L) atTop :=
      liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset)
    _ ≤ limsup (fun j => ρ j L) atTop := liminf_le_limsup
    _ ≤ ν L := b.1 L hL
    _ ≤ ν U := measure_mono hout

theorem LocalWeak.unique [LocallyCompactSpace X] {ρ : ℕ → Measure X} {μ ν : Measure X}
    (a : LocalWeak ρ μ) (b : LocalWeak ρ ν) (hμ : Radon μ) (hν : Radon ν) : μ = ν :=
  le_antisymm (a.le b hμ hν) (b.le a hν hμ)

/-- Local convergence measured by the L¹ distances of the a.e. finite representatives. -/
def LocalL1 (dx : Measure X) (v : ℕ → FieldOn X) (u : FieldOn X) : Prop :=
  ∀ K, IsCompact K → Tendsto
    (fun i => ∫⁻ x in K, ENNReal.ofReal |(v i x).toReal - (u x).toReal| ∂dx) atTop (𝓝 0)

def GlobalL1 (dx : Measure X) (v : ℕ → FieldOn X) (u : FieldOn X) : Prop :=
  Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |(v i x).toReal - (u x).toReal| ∂dx) atTop (𝓝 0)

def ZeroTrace (u : FieldOn X) : Prop := Tendsto u (cocompact X) (𝓝 0)

def MassBound (ρ : ℕ → Measure X) : Prop := ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ρ i univ ≤ C

end Limits

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- Elementary symmetric function, written as a sum of principal minors. -/
def sigma (k : ℕ) (A : Mat n) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k,
    (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

def closedCone (k : ℕ) (A : Mat n) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ sigma j A

def hessian (f : Point n → ℝ) (x : Point n) : Mat n :=
  Matrix.of fun i j => (fderiv ℝ (fderiv ℝ f) x) (Pi.single i 1) (Pi.single j 1)

def F (k : ℕ) (f : Point n → ℝ) (x : Point n) : ℝ := sigma k (hessian f x)

variable {Ω : Set (Point n)}

def dx (Ω : Set (Point n)) : Measure Ω := Measure.comap Subtype.val volume

/-- Test at a finite contact point by a quadratic of Hessian A. -/
def touches (u : FieldOn Ω) (x : Ω) (c : ℝ) (p : Point n) (A : Mat n) : Prop :=
  u x = ↑c ∧ ∀ᶠ y in 𝓝 x, u y ≤
    (↑(c + (∑ i, p i * (y.val i - x.val i)) +
      (∑ i, ∑ j, A i j * (y.val i - x.val i) * (y.val j - x.val j)) / 2) : EReal)

/-- Proper viscosity k-convex representative. An open patch of poles is excluded. -/
structure Phi (k : ℕ) (u : FieldOn Ω) : Prop where
  upper : UpperSemicontinuous u
  noTop : ∀ x, u x ≠ ⊤
  proper : ∀ U : Set Ω, IsOpen U → U.Nonempty → ∃ x ∈ U, u x ≠ ⊥
  test : ∀ x c p A, A.IsSymm → touches u x c p A → closedCone k A

theorem Phi.maximum {u v : FieldOn Ω} {k : ℕ} (hu : Phi k u) (hv : Phi k v) :
    Phi k (u ⊔ v) := by
  refine ⟨hu.upper.sup hv.upper, ?_, ?_, ?_⟩
  · intro x
    exact (max_lt (lt_top_iff_ne_top.mpr (hu.noTop x))
      (lt_top_iff_ne_top.mpr (hv.noTop x))).ne
  · intro U ho hU
    obtain ⟨x, hx, hp⟩ := hu.proper U ho hU
    exact ⟨x, hx, (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp) (le_sup_left : u x ≤ (u ⊔ v) x)).ne'⟩
  · rintro x c p A hA ⟨he, hab⟩
    rw [Pi.sup_apply] at he
    rcases le_total (u x) (v x) with h | h
    · rw [sup_eq_right.mpr h] at he
      exact hv.test x c p A hA ⟨he, hab.mono fun y hy => le_trans le_sup_right hy⟩
    · rw [sup_eq_left.mpr h] at he
      exact hu.test x c p A hA ⟨he, hab.mono fun y hy => le_trans le_sup_left hy⟩

/-- Approximations need be smooth and admissible only locally, eventually
on each compact subset. The values of their extensions outside do not enter
the compact upper bound. -/
def Approximates (k : ℕ) (u : FieldOn Ω) (v : ℕ → Point n → ℝ) : Prop :=
  LocalL1 (dx Ω) (fun i x => ↑(v i x.val)) u ∧
  ∀ K : Set Ω, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K,
    ContDiffAt ℝ 2 (v i) x.val ∧ closedCone k (hessian (v i) x.val)

def smoothMeasure (k : ℕ) (Ω : Set (Point n)) (f : Point n → ℝ) : Measure Ω :=
  (dx Ω).withDensity fun x => ENNReal.ofReal (F k f x.val)

/-- A graph characterization by smooth approximation, including existence of
an approximating sequence, so the universal clause cannot be vacuous. -/
structure HasHessian (k : ℕ) (u : FieldOn Ω) (μ : Measure Ω) : Prop where
  admissible : Phi k u
  finiteAE : ∀ᵐ x ∂dx Ω, u x ≠ ⊥
  integrable : ∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)
  radon : Radon μ
  approx : ∃ v, Approximates k u v
  weak : ∀ v, Approximates k u v → LocalWeak (fun i => smoothMeasure k Ω (v i)) μ

theorem HasHessian.unique (hΩ : IsOpen Ω) {u : FieldOn Ω} {μ ν : Measure Ω} {k : ℕ}
    (hu : HasHessian k u μ) (hv : HasHessian k u ν) : μ = ν := by
  let _ := hΩ.locallyCompactSpace
  obtain ⟨v, h⟩ := hu.approx
  exact (hu.weak v h).unique (hv.weak v h) hu.radon hv.radon

/-- (1.4). The bound is common to the entire sequence. -/
def BoundaryClass (k : ℕ) (M : FieldOn Ω → Measure Ω) (u : FieldOn Ω) : Prop :=
  Phi k u ∧ ∃ v : ℕ → FieldOn Ω, (∀ i, Phi k (v i) ∧ ZeroTrace (v i) ∧
    ∃ C : ℝ, ∀ x, (↑(-C) : EReal) ≤ v i x ∧ v i x ≤ ↑C) ∧
    LocalL1 (dx Ω) v u ∧ MassBound (fun i => M (v i))

def Hyperconvex (k : ℕ) (Ω : Set (Point n)) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
  ∃ r : Ω → ℝ, Continuous r ∧ Phi k (liftField r) ∧ (∀ x, r x < 0) ∧ ZeroTrace (liftField r)

def admissibleTests (k : ℕ) (Ω : Set (Point n)) : Set (Ω → ℝ) :=
  {z | Phi k (liftField z) ∧ ∀ x, z x ∈ Icc (-1 : ℝ) 0}

end Hessian
