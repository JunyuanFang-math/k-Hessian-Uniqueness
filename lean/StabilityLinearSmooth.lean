import SectionFive

/-! The linear endpoint. For a nonnegative compactly supported difference,
the quadratic test in Green's identity controls its L¹ norm by the total
variation of the Laplacian. The constant is uniform over the supports. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Hessian.Verified
open SmoothIBP

variable {n : ℕ} {K : Set (Point n)} {g : Point n → ℝ}

theorem linear_integrable (hK : IsCompact K) (hg : ContDiff ℝ 2 g)
    (hz : ∀ x ∉ K, g x = 0) : Integrable g volume ∧ Integrable (F 1 g) volume := by
  have aux {f : Point n → ℝ} (hf : Continuous f) (h : ∀ x ∉ K, f x = 0) :
      Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset (μ := volume)
      (show Function.support f ⊆ K from fun x hx => Classical.byContradiction fun hn => hx (h x hn))).mp
      (hf.continuousOn.integrableOn_compact hK)
  refine ⟨aux hg.continuous hz, aux (continuous_F 1 hg) ?_⟩
  intro x hx
  have h0 : g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  rw [F, Sigma.sigma_one]
  simp [hessian, (h0.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), Matrix.trace]

private theorem laplace_green {q : Point n → ℝ} (hK : IsCompact K)
    (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q) (hz : ∀ x ∉ K, g x = 0) :
    (∫ x in K, q x * F 1 g x) = ∫ x in K, g x * F 1 q x := by
  let A := fun i j : Fin n => fun _ : Point n => if i = j then (1 : ℝ) else 0
  have h (p : Point n → ℝ) (x) : lin A p x = F 1 p x := by
    simp [lin, A, F, Sigma.sigma_one, Matrix.trace]
  have he := green (A := A) hK hg hq (fun _ _ => contDiff_const) hz
    (fun _ _ i j => by simp [A,eq_comm]) (fun _ _ j => by simp [D,A])
  simp_rw [h] at he
  exact he

/-- Uniform bound for the compactly supported smooth differences. -/
theorem linear_smooth_bound {Ω : Set (Point n)} (hn : 1 ≤ n)
    (hΩ : Bornology.IsBounded Ω) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Point n → ℝ, ContDiff ℝ 2 g → (∀ x, 0 ≤ g x) →
      (∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, g x = 0) →
      (∫ x, |F 1 g x|) ≤ M → (∫ x, |g x|) ≤ B := by
  let q : Point n → ℝ := Quadratic.q (1/2) 0
  have hq : ContDiff ℝ 2 q := Quadratic.smooth _ _
  have hqn (x : Point n) : F 1 q x = n := by
    simp [q,Quadratic.density]
  obtain ⟨R,hR⟩ := hΩ.isCompact_closure.bddAbove_image hq.continuous.abs.continuousOn
  refine ⟨|R| * M, by positivity, ?_⟩
  rintro g hg hg0 ⟨L,hL,hLΩ,hz⟩ hm
  have hi := (linear_integrable hL hg hz).2
  have htest := laplace_green hL hg hq hz
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  simp_rw [abs_of_nonneg (hg0 _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ x in L, g x * F 1 q x := by
      refine setIntegral_mono_on (hg.continuous.continuousOn.integrableOn_compact hL)
        ((hg.continuous.mul (continuous_F 1 hq)).continuousOn.integrableOn_compact hL)
        hL.measurableSet (fun x _ => ?_)
      rw [hqn]
      exact le_mul_of_one_le_right (hg0 x) hn'
    _ = ∫ x in L, q x * F 1 g x := htest.symm
    _ ≤ ∫ x in L, |R| * |F 1 g x| := by
      refine setIntegral_mono_on
        ((hq.continuous.mul (continuous_F 1 hg)).continuousOn.integrableOn_compact hL)
        (hi.abs.const_mul _).integrableOn hL.measurableSet (fun x hx => ?_)
      have hqR : |q x| ≤ R := hR ⟨x,subset_closure (hLΩ hx),rfl⟩
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hqR.trans (le_abs_self _)) (abs_nonneg _)))
    _ ≤ |R| * M := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi.abs
        (Eventually.of_forall fun _ => abs_nonneg _)).trans hm) (abs_nonneg _)

end Hessian.Verified
