import Hessian.BallMass

/-! Uniform diagonal shifts for the ball problem. -/
open Metric Set Filter Topology Matrix
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean

variable {n k : ℕ}

/-- A single shift works for a compact family, in every order from 1 to k.
After scaling by a small positive parameter the matrices approach the identity. -/
theorem uniform_large_shift {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) (hkn : k ≤ n) {A : Y → Mat n}
    (hA : Continuous A) (c : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |c| < Hessian.sigma j (A y + t • (1 : Mat n)) := by
  have hall : ∀ᶠ s : ℝ in 𝓝 0, ∀ j ∈ Finset.Icc 1 k, ∀ y ∈ K,
      s^j * |c| < Hessian.sigma j ((1 : Mat n) + s • A y) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    obtain ⟨hj,hjk⟩ := Finset.mem_Icc.mp hj
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : ℝ × Y => Hessian.sigma j ((1 : Mat n) + z.1 • A z.2)) := by
      simp_rw [Sigma.sigma_eq]
      exact (MatrixPart.continuous_sigma j).comp
        (continuous_const.add (continuous_fst.smul (hA.comp continuous_snd)))
    have hd : Continuous (fun z : ℝ × Y => z.1^j * |c|) :=
      (continuous_fst.pow j).mul continuous_const
    apply (isOpen_lt hd hc).mem_nhds
    simp only [Set.mem_ofPred_eq, zero_smul, add_zero, zero_pow (by omega : j ≠ 0), zero_mul,
      Quadratic.sigma_one]
    exact Nat.cast_pos.mpr (Nat.choose_pos (hjk.trans hkn))
  obtain ⟨s,hs,h⟩ := (eventually_mem_nhdsWithin.and
    (hall.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  change 0 < s at hs
  refine ⟨s⁻¹, inv_pos.mpr hs, fun y hy j hj hjk => ?_⟩
  have he : (1 : Mat n) + s • A y = s • (A y + s⁻¹ • (1 : Mat n)) := by
    rw [smul_add, smul_inv_smul₀ hs.ne', add_comm]
  have ht := h j (Finset.mem_Icc.mpr ⟨hj,hjk⟩) y hy
  rw [he, Chain.sigma_smul] at ht
  exact lt_of_mul_lt_mul_left ht (pow_nonneg hs.le j)

/-- The single-matrix case, useful for solving quadratic boundary data. -/
theorem large_shift (hk : 1 ≤ k) (hkn : k ≤ n) (A : Mat n) (hs : Aᵀ = A) (c : ℝ) :
    ∃ t : ℝ, 0 < t ∧ Chain.Admissible k (A + t • (1 : Mat n)) ∧
      c < Hessian.sigma k (A + t • (1 : Mat n)) := by
  obtain ⟨t,ht,h⟩ := uniform_large_shift (isCompact_singleton (x := A)) hkn continuous_id c
  specialize h A (mem_singleton A)
  exact ⟨t,ht,⟨by rw [transpose_add, transpose_smul, transpose_one, hs],
    fun j hj hjk => (abs_nonneg c).trans (h j hj hjk).le⟩,
    (le_abs_self c).trans_lt (h k hk le_rfl)⟩

theorem radial_D2 {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) (x : Space ι) :
    D2 (fun y => t / 2 * (‖y‖^2 - 1)) x = t • 1 := by
  obtain ⟨z,rfl⟩ := (plane ι).surjective x
  rw [← plane_d2]
  have he : (fun y : Space ι => t / 2 * (‖y‖^2 - 1)) ∘ plane ι =
      Quadratic.q (t / 2) (-(t / 2)) := by
    ext a
    rw [Function.comp_apply,plane_norm,Quadratic.q]
    ring
  rw [he, Quadratic.matrix, show 2*(t/2) = t by ring]

end Hessian.Reg

