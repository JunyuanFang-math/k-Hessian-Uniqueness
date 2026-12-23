import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Order.Star.Real
import Hessian.TW2Means
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Distribution.Distribution

/-! # Operators (1.3), (2.8), (2.9) and ellipsoid averages -/
noncomputable section
open MeasureTheory Set Topology
open scoped Distributions Matrix
namespace TW2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Domain (n : ℕ) := TopologicalSpace.Opens (Space n)

variable {n : ℕ}

def basisVec (i : Fin n) : Space n := EuclideanSpace.single i 1

/-- Sum of principal minors. We spell out the empty and one-by-one cases. -/
def minors (k : ℕ) (A : Mat n) : ℝ :=
  match k with
  | 0 => 1
  | 1 => A.trace
  | k + 2 => ∑ S ∈ Finset.univ.powersetCard (k + 2),
      (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det

def hess (u : Space n → ℝ) (x : Space n) : Mat n :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ u) x (basisVec i) (basisVec j)

def F (k : ℕ) (u : Space n → ℝ) (x : Space n) : ℝ := minors k (hess u x)

def Cone (k : ℕ) (B : Mat n) : Prop :=
  B.IsHermitian ∧ ∀ j, 1 ≤ j → j ≤ k → 0 ≤ minors j B

/-- Matrix polar, written with its positive semidefinite condition explicit. -/
def Dual (k : ℕ) (A : Mat n) : Prop :=
  A.PosSemidef ∧ ∀ B, Cone k B → 0 ≤ (A * B).trace

lemma Dual.one {k : ℕ} (hk : 1 ≤ k) : Dual k (1 : Mat n) := by
  refine ⟨Matrix.PosSemidef.one, fun B h => ?_⟩
  rw [one_mul]
  exact h.2 1 le_rfl hk

lemma Dual.perturb {k : ℕ} (hk : 1 ≤ k) {A : Mat n} (ha : Dual k A) {r : ℝ}
    (hr : 0 < r) : Dual k (A + r • (1 : Mat n)) ∧ (A + r • (1 : Mat n)).PosDef := by
  have hp : (A + r • (1 : Mat n)).PosDef :=
    Matrix.PosDef.posSemidef_add ha.1 (Matrix.PosDef.one.smul hr)
  refine ⟨⟨hp.posSemidef, fun B hB => ?_⟩, hp⟩
  rw [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul]
  exact add_nonneg (ha.2 _ hB) (mul_nonneg hr.le ((Dual.one hk).2 B hB))

/-- The normalized volume of a closed ellipsoid with shape A. -/
def Ellipsoid (A : Mat n) (t : Mean (Space n)) : Prop :=
  t.μ ≪ volume ∧ t.μ = (volume t.K)⁻¹ • volume.restrict t.K ∧
    ∃ r : ℝ, 0 < r ∧ t.K = {y |
      let z : Fin n → ℝ := ⇑(y - t.x)
      dotProduct z (A⁻¹ *ᵥ z) ≤ r^2}

def Tests (n k : ℕ) (t : Mean (Space n)) :=
  ∃ A : Mat n, Dual k A ∧ A.PosDef ∧ Ellipsoid A t

def KConvex (k : ℕ) (U : Set (Space n)) := Admissible (Tests n k) U

def SmoothK (k : ℕ) (U : Set (Space n)) (u : Space n → ℝ) :=
  ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Cone k (hess u x)

/-- Action of the second directional derivatives of a distribution. -/
def distHess {Ω : Domain n} (T : 𝓓'(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) : Mat n :=
  Matrix.of fun i j =>
    T (TestFunction.lineDerivCLM ℝ (basisVec j)
      (TestFunction.lineDerivCLM ℝ (basisVec i) φ : 𝓓(Ω, ℝ)))

def PositiveFor {Ω : Domain n} (T : 𝓓'(Ω, ℝ)) (A : Mat n) :=
  ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ (A * distHess T φ).trace

def Represents {Ω : Domain n} (T : 𝓓'(Ω, ℝ)) (u : Space n → EReal) :=
  ProperAE volume Ω u ∧ LocallyIntegrableOn (fun x => (u x).toReal) Ω volume ∧
    Distribution.ofFun Ω (fun x => (u x).toReal) volume ⊤ = T

end TW2
