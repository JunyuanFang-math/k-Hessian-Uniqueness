import ExistWeakUnitDef
import Hessian.UnitPerron

/-! Globally defined obstacles for the normalized Dirichlet problem. -/
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Verified.Barrier
open TW2Bridge Quadratic
variable {n k : ℕ}

def D (n : ℕ) := coord n '' ball 0 1
def K (n : ℕ) := coord n '' closedBall 0 1

theorem isOpenD (n : ℕ) : IsOpen (D n) := Poisson.open_ball _ _
theorem compactK (n : ℕ) : IsCompact (K n) :=
  (isCompact_closedBall _ _).image (coord n).continuous
theorem inside (n : ℕ) : D n ⊆ K n := image_mono ball_subset_closedBall

theorem sphere_eq {x : Point n} (hx : x ∈ K n) (hn : x ∉ D n) : normSq x = 1 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have he : ‖y‖ = 1 := by
    rw [mem_closedBall,dist_zero_right] at hy
    exact hy.eq_of_not_lt (fun h => hn ⟨y,by rwa [mem_ball,dist_zero_right],rfl⟩)
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [he,one_pow] at h
  conv => rhs; rw [h]
  simp only [normSq,sq]
  rfl

theorem sq_lt {x : Point n} (hx : x ∈ D n) : normSq x < 1 := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [mem_ball,dist_zero_right] at hy
  have he : normSq (coord n y) = ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [normSq,sq]
    rfl
  rw [he]
  nlinarith [norm_nonneg y]

theorem cutoff (n : ℕ) : ∃ φ : Point n → ℝ, ContDiff ℝ 2 φ ∧
    HasCompactSupport φ ∧ ∀ x ∈ K n, φ x = 1 := by
  obtain ⟨r,hr⟩ := (compactK n).isBounded.subset_ball 0
  obtain ⟨φ,hφ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_ball (compactK n).isClosed hr
  exact ⟨φ,hφ,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    (hs.subset.trans ball_subset_closedBall),fun x hx => (he x).mp hx⟩

theorem compact_lip {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z : X, ‖g z - g x‖ ≤ L * ‖z-x‖ := by
  obtain ⟨L,hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  refine ⟨L,(norm_nonneg _).trans (hL 0),fun x z => ?_⟩
  exact (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := g) (C := L)
    (fun y _ => hg.differentiable one_ne_zero y) (fun y _ => hL y) (mem_univ x) (mem_univ z)

set_option maxHeartbeats 400000 in
theorem grad_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z : X, ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ L * ‖z-x‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  exact compact_lip h1 (hc.fderiv ℝ)

set_option maxHeartbeats 400000 in
theorem compact_semi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, ∀ x h : X, g (x+h) + g (x-h) - 2*g x ≤ C*‖h‖^2 := by
  obtain ⟨L,hpos,hb⟩ := grad_bound hg hc
  have ht (x h : X) : g (x+h) - g x - fderiv ℝ g x h ≤ L * ‖h‖^2 := by
    have hy : x+h ∈ closedBall x ‖h‖ := by simp [mem_closedBall,dist_eq_norm]
    have he := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := g) (C := L * ‖h‖) (φ := fderiv ℝ g x)
      (fun z _ => hg.differentiable (by norm_num) z)
      (fun z hz => (hb x z).trans (mul_le_mul_of_nonneg_left
        (show ‖z-x‖ ≤ ‖h‖ by rw [← dist_eq_norm]; exact hz) hpos))
      (mem_closedBall_self (norm_nonneg h)) hy
    rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at he
    exact (le_abs_self _).trans he
  refine ⟨2*L,fun x h => ?_⟩
  have hneg := ht x (-h)
  rw [← sub_eq_add_neg,map_neg,norm_neg] at hneg
  linarith only [ht x h,hneg]

theorem quad_semi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ x h : Point n, q a b (x+h) + q a b (x-h) - 2*q a b x ≤ C*‖h‖^2 := by
  refine ⟨2*a*n,fun x h => ?_⟩
  have he : normSq (x+h) + normSq (x-h) = 2*normSq x + 2*normSq h := by
    simp only [normSq,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hb : normSq h ≤ (n:ℝ)*‖h‖^2 := by
    have hi (i : Fin n) : h i * h i ≤ ‖h‖^2 := by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm h i) 2
    simpa [normSq] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  unfold q
  nlinarith only [congrArg (fun t => a * t) he,mul_le_mul_of_nonneg_left hb ha.le]

set_option maxHeartbeats 800000 in
theorem global_shift (hk : 1 ≤ k) (hkn : k ≤ n) {g : Point n → ℝ}
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, Chain.Admissible k (hessian (g + q t (-t)) x) ∧
      1 < F k (g + q t (-t)) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h2 := h1.continuous_fderiv one_ne_zero
  let A := fun L : Point n →L[ℝ] Point n →L[ℝ] ℝ =>
    (fun i j => L (Pi.single i 1) (Pi.single j 1) : Mat n)
  have hA : Continuous A := continuous_matrix fun _ _ =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨t,ht,h⟩ := Reg.uniform_large_shift (((hc.fderiv ℝ).fderiv ℝ).isCompact_range h2)
    hkn hA 1
  refine ⟨t/2,half_pos ht,fun x => ?_⟩
  have he : hessian (g + q (t/2) (-(t/2))) x = hessian g x + t • (1 : Mat n) := by
    rw [Addition.hessian_sum hg.contDiffAt (smooth _ _).contDiffAt,Quadratic.matrix,
      mul_div_cancel₀ _ two_ne_zero]
  have hσ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : 1 < sigma j (hessian g x + t • (1 : Mat n)) := by
    exact (le_abs_self _).trans_lt (h _ (mem_range_self x) j hj hjk)
  unfold F
  rw [he]
  exact ⟨⟨by rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,
    SmoothIBP.symm_hess hg],fun j hj hjk => zero_le_one.trans (hσ j hj hjk).le⟩,hσ k hk le_rfl⟩

end Hessian.Verified.Barrier
