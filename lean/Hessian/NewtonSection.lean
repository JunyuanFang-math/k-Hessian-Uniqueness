import Hessian.PolarCone
import Hessian.SmoothIBPPath
import Hessian.TensorTrace
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! The normalization and the four parts of Proposition 2.4, in the
coordinates of the principal-minor definition of σ. The same full tensor
is used for distinct arguments, the diagonal, and the derivative. -/
open Matrix Hessian.MatrixPart Filter Topology Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Hessian.Newton
variable {n j : ℕ}

/-- The derivative in direction B (H in Section 2.2) equals tr(Tⱼ(A) B). -/
theorem normalization (j : ℕ) (A B : Mat n) (hb : Bᵀ = B) :
    HasDerivAt (fun t : ℝ => Hessian.sigma (j+1) (A + t • B))
      (Matrix.trace (tensor A j * B)) 0 := by
  have h := ClassicalBounds.along ((SmoothIBP.sigma_smooth (j+1)).differentiable
    (by norm_num) A) B
  have he : SmoothIBP.trPair (tensor A j) B = Matrix.trace (tensor A j * B) := by
    simp only [SmoothIBP.trPair, Matrix.trace, diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      congrArg (fun b => tensor A j i l * b) (congrArg (fun T : Mat n => T l i) hb)
  rw [← he, ← SmoothIBP.first_variation j A B hb]
  exact h

/-- Part (i) of Proposition 2.4, including the zeroth tensor. -/
theorem property_i (j : ℕ) (A : Mat n) (ha : Aᵀ = A) :
    tensor A 0 = 1 ∧ Matrix.trace (tensor A j) = ((n:ℝ) - j) * Hessian.sigma j A := by
  rw [Sigma.sigma_eq, trace ha, Fintype.card_fin]
  exact ⟨tensor_zero A,rfl⟩

/-- Diagonal normalization in Subsection 2.2 and the derivative in Proposition 2.4(ii). -/
theorem property_ii (A H : Mat n) (a : Fin j) :
    full (j := j) (fun _ => A) = tensor A j ∧
    ∀ i l, HasDerivAt (fun t : ℝ => tensor (A + t • H) j i l)
      ((j:ℝ) * full (Function.update (fun _ => A) a H) i l) 0 := by
  refine ⟨full_diag j A, fun i l => ?_⟩
  have h := diff j A H i l
  rw [full_deriv A H a] at h
  exact h

/-- Part (iii) of Proposition 2.4 for arbitrary admissible inputs, including on the
boundary of the cone. -/
theorem property_iii (hj : j < n) (A : Fin j → Mat n)
    (ha : ∀ b, (A b)ᵀ = A b ∧ closedCone (j+1) (A b)) :
    (full A).PosSemidef := by
  exact full_positive (by simpa using hj : j < Fintype.card (Fin n)) A
    (fun b => (Sigma.admissible_iff hj).mp (ha b))

/-- Part (iv) of Proposition 2.4 for every column, with the same coordinates as D²u. -/
theorem property_iv (u : Fin j → Point n → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a))
    (x : Point n) (l : Fin n) :
    ∑ i, fderiv ℝ (fun y => full (fun a => hessian (u a) y) i l) x (Pi.single i 1) = 0 :=
  congrFun (full_div (fun i => Pi.single i 1) u hu x) l


/-- Local form of (iv) of Proposition 2.4. The fields need only be C³ in
a neighborhood of x. -/
theorem property_iv_at (u : Fin j → Point n → ℝ) (x : Point n)
    (hu : ∀ a, ContDiffAt ℝ 3 (u a) x) (l : Fin n) :
    ∑ i, fderiv ℝ (fun y => full (fun a => hessian (u a) y) i l) x (Pi.single i 1) = 0 := by
  have he : ∀ᶠ y in 𝓝 x, ∀ a, ContDiffAt ℝ 3 (u a) y :=
    eventually_all.mpr fun a => (hu a).eventually (by norm_num)
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp he
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let v := fun a y => b y * u a y
  have hv : ∀ a, ContDiff ℝ 3 (v a) := by
    intro a
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact (b.contDiff (n := 3)).contDiffAt.mul (hr' hy a)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [v,hz]
  have hh : ∀ᶠ y in 𝓝 x, ∀ a, hessian (v a) y = hessian (u a) y := by
    apply eventually_all.mpr
    intro a
    have heq : v a =ᶠ[𝓝 x] u a := by
      filter_upwards [b.eventuallyEq_one] with y hy
      simp [v,hy]
    filter_upwards [(heq.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with z hz
    simp [hessian,hz]
  refine Eq.trans ?_ (property_iv v hv x l)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y => full (fun a => hessian (u a) y) i l) =ᶠ[𝓝 x]
      (fun y => full (fun a => hessian (v a) y) i l) := by
    filter_upwards [hh] with y hy
    simp_rw [hy]
  rw [h.fderiv_eq]

end Hessian.Newton
