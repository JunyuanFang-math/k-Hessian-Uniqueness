import Hessian.GradientMatrix
import Hessian.UnitBarrierShift

/-! The ball problem in [46, Theorem 3.2] for boundary data with a quadratic
extension. We allow the extension to have an indefinite Hessian. -/
open Filter Metric Set Topology Matrix
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean

variable {n k : ℕ}

/-- Positivity at the highest order propagates to every lower order. -/
theorem strict_lower_sigma (hkn : k ≤ n) {A : Mat n} (hA : Chain.Admissible k A)
    (hp : 0 < sigma k A) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : 0 < sigma j A := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases hjk.eq_or_lt with h | h
    · exact h.symm ▸ hp
    · have hp' := Gradient.strict (by omega) hkn hA hp
      exact ih (by omega) ⟨hA.1,fun i hi hl => hA.2 i hi (by omega)⟩ hp' (by omega)

/-- At the least admissible diagonal shift with σₖ ≥ c, equality holds.
If the inequality were strict, all the lower elementary symmetric functions would also be
strictly positive and one could decrease the shift. -/
private theorem least_shift (hk : 1 ≤ k) (hkn : k ≤ n) (A : Mat n) (hs : Aᵀ = A)
    {c : ℝ} (hc : 0 ≤ c)
    (hex : ∃ t : ℝ, Chain.Admissible k (A + t • (1 : Mat n)) ∧ c ≤ sigma k (A + t • 1)) :
    ∃ t : ℝ, Chain.Admissible k (A + t • (1 : Mat n)) ∧ sigma k (A + t • 1) = c := by
  let M : ℝ → Mat n := fun t => A + t • (1 : Mat n)
  let S : Set ℝ := {t | Chain.Admissible k (M t) ∧ c ≤ sigma k (M t)}
  have hM : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have hsig (j : ℕ) : Continuous (fun t => sigma j (M t)) := by
    simp_rw [Sigma.sigma_eq]
    exact (MatrixPart.continuous_sigma j).comp hM
  have hS : IsClosed S := by
    have hf : {t | Chain.Admissible k (M t)} = M ⁻¹' closure {B | MatrixPart.cone k B} := by
      ext t
      exact Sigma.admissible_iff hkn
    change IsClosed ({t | Chain.Admissible k (M t)} ∩ {t | c ≤ sigma k (M t)})
    rw [hf]
    exact (isClosed_closure.preimage hM).inter (isClosed_le continuous_const (hsig k))
  have hB : BddBelow S := by
    refine ⟨-A.trace / n, ?_⟩
    intro t ht
    have htr := ht.1.2 1 le_rfl hk
    rw [Sigma.sigma_one] at htr
    simp only [M, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hk.trans hkn) : (0:ℝ) < n)).mpr
    linarith
  let t := sInf S
  have ht : t ∈ S := hS.csInf_mem hex hB
  refine ⟨t, ht.1, le_antisymm ?_ ht.2⟩
  by_contra! h
  change c < sigma k (M t) at h
  have hall : ∀ᶠ s in 𝓝 t, ∀ j ∈ Icc 1 k, 0 < sigma j (M s) := by
    apply (eventually_all_finite (finite_Icc _ _)).mpr
    intro j hj
    exact (hsig j).continuousAt.eventually
      (lt_mem_nhds (strict_lower_sigma hkn ht.1 (hc.trans_lt h) hj.1 hj.2))
  have hgt : ∀ᶠ s in 𝓝 t, c < sigma k (M s) :=
    (hsig k).continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨s,hs',hj,he⟩ := ((frequently_lt_nhds t).and_eventually (hall.and hgt)).exists
  have hmem : s ∈ S := by
    refine ⟨⟨?_,fun i hi hik => (hj i ⟨hi,hik⟩).le⟩,he.le⟩
    simp only [M,transpose_add,transpose_smul,transpose_one,hs]
  exact hs'.not_ge (csInf_le hB hmem)

/-- Diagonal shift to a prescribed nonnegative level. The initial symmetric
matrix need not be admissible. -/
theorem exact_shift (hk : 1 ≤ k) (hkn : k ≤ n) (A : Mat n) (hs : Aᵀ = A)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ t : ℝ, Chain.Admissible k (A + t • (1 : Mat n)) ∧ sigma k (A + t • 1) = c := by
  obtain ⟨t,_,ht,he⟩ := large_shift hk hkn A hs c
  exact least_shift hk hkn A hs hc ⟨t,ht,he.le⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem radial_D2_radius (t R : ℝ) (x : Y) :
    D2 (fun y => t / 2 * (‖y‖^2 - R^2)) x = t • 1 := by
  have he : (fun y : Y => t / 2 * (‖y‖^2 - R^2)) =
      fun y => t / 2 * (‖y‖^2 - 1) + t / 2 * (1 - R^2) := by
    ext y
    ring
  rw [he, ← radial_D2 t x]
  unfold D2
  simp_rw [show fderiv ℝ (fun y : Y => t / 2 * (‖y‖^2 - 1) + t / 2 * (1 - R^2)) =
      fderiv ℝ (fun y => t / 2 * (‖y‖^2 - 1)) from funext fun _ => fderiv_add_const _]

/-- On any ball centered at zero, a constant Hessian extension can be adjusted by
a multiple of the quadratic defining function. This constructs an admissible
solution for any nonnegative constant right-hand side. -/
theorem quadratic_dirichlet (hk : 1 ≤ k) (hkn : k ≤ N)
    {R c : ℝ} (hc : 0 ≤ c) {f : Y → ℝ}
    (hf : ContDiff ℝ ∞ f) (hA : ∀ x ∈ ball 0 R, D2 f x = D2 f 0) :
    ∃ p, smooth k R p ∧ (∀ y ∈ sphere 0 R, p y = f y) ∧
      ∀ y ∈ ball 0 R, op k p y = c := by
  have hs : (D2 f 0)ᵀ = D2 f 0 := by
    ext i j
    exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  obtain ⟨t,ht,he⟩ := exact_shift hk hkn (D2 f 0) hs hc
  let q := fun y : Y => t / 2 * (‖y‖^2 - R^2)
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hd (x : Y) (hx : x ∈ ball 0 R) : D2 (f + q) x = D2 f 0 + t • 1 := by
    rw [Liouville.Euclidean.add hf.contDiffOn hq.contDiffOn hx, hA x hx, radial_D2_radius t R x]
  refine ⟨f + q, ⟨(hf.add hq).continuous.continuousOn, (hf.add hq).contDiffOn, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [hd x hx]
    exact ht
  · intro x hx
    have heq : ‖x‖ = R := by simpa only [mem_sphere,dist_zero_right] using hx
    simp [q, heq]
  · intro x hx
    rw [op, hd x hx, he]

/-- Quadratic boundary data on spheres, including restrictions of indefinite
quadratic forms and arbitrary affine terms. -/
theorem bilinear_dirichlet (hk : 1 ≤ k) (hkn : k ≤ N) {R c : ℝ} (hc : 0 ≤ c)
    (L : Y →L[ℝ] Y →L[ℝ] ℝ) (b : Y →L[ℝ] ℝ) (d : ℝ) :
    ∃ p, smooth k R p ∧ (∀ y ∈ sphere 0 R, p y = L y y + b y + d) ∧
      ∀ y ∈ ball 0 R, op k p y = c := by
  have hf : ContDiff ℝ ∞ (fun y => L y y + b y + d) :=
    (((L.contDiff.clm_apply contDiff_id).add b.contDiff).add contDiff_const)
  apply quadratic_dirichlet hk hkn hc hf
  intro x _
  have hdiff : fderiv ℝ (fun y => L y y + b y + d) = fun y => (L + L.flip) y + b := by
    funext y
    rw [fderiv_add_const]
    exact ((L.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)).add b.hasFDerivAt).fderiv
  unfold D2
  rw [hdiff, fderiv_add_const, fderiv_add_const, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]

/-- The unit-ball assertion of [46, Theorem 3.2] for every quadratic datum. -/
theorem unit_quadratic (hk : 1 ≤ k) (hkn : k ≤ N) (L : Y →L[ℝ] Y →L[ℝ] ℝ)
    (b : Y →L[ℝ] ℝ) (d : ℝ) :
    ∃ p, smooth k 1 p ∧ (∀ y ∈ sphere 0 1, p y = L y y + b y + d) ∧
      ∀ y ∈ ball 0 1, op k p y = 1 :=
  bilinear_dirichlet hk hkn zero_le_one L b d

/-- The initial problem with affine datum. -/
theorem unit_affine (hk : 1 ≤ k) (hkn : k ≤ N) (b : Y →L[ℝ] ℝ) (d : ℝ) :
    ∃ p, smooth k 1 p ∧ (∀ y ∈ sphere 0 1, p y = b y + d) ∧
      ∀ y ∈ ball 0 1, op k p y = 1 := by
  simpa using unit_quadratic hk hkn 0 b d

end Hessian.Reg
