import ExistPoissonPoly

/-! For polynomial data, solve the zero Dirichlet problem by inverting
p ↦ Δ(p q), where q is the quadratic defining a Euclidean ball. -/
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Verified.Poisson
open TW2Bridge
variable {n m : ℕ} {u v : Point n → ℝ} {D : Set (Point n)}

theorem admissible {x : Point n} (h : 0 ≤ F 1 u x) : closedCone 1 (hessian u x) := by
  intro j hj hj'
  rwa [le_antisymm hj' hj]

def spherePoly (a : TW2.Space n) (r : ℝ) (x : Point n) :=
  (∑ i, (x i - a i)^2) - r^2

theorem sphere_eval (a y : TW2.Space n) (r : ℝ) :
    spherePoly a r (coord n y) = dist y a ^ 2 - r ^ 2 := by
  simp only [spherePoly,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  rfl

theorem sphere_degree (a : TW2.Space n) (r : ℝ) : spherePoly a r ∈ P n 2 := by
  have h (i : Fin n) : (fun x : Point n => x i - a i) ∈ P n 1 :=
    (P n 1).sub_mem (P_coord i) (P_const _ _ _)
  have he : spherePoly a r =
      (∑ i : Fin n, fun x : Point n => (x i - a i)^2) - (fun _ => r^2) := by
    ext x
    simp [spherePoly]
  rw [he]
  refine (P n 2).sub_mem ((P n 2).sum_mem fun i _ => ?_) (P_const _ _ _)
  simp only [sq]
  exact P_mul (h i) (h i)

theorem open_ball (a : TW2.Space n) (r : ℝ) : IsOpen (coord n '' ball a r) :=
  (coord n).isOpenMap _ isOpen_ball

theorem bounded_ball (a : TW2.Space n) (r : ℝ) : Bornology.IsBounded (coord n '' ball a r) :=
  ((isCompact_closedBall a r).image (coord n).continuous).isBounded.subset
    (image_mono ball_subset_closedBall)

theorem sphere_frontier (a : TW2.Space n) {r : ℝ} (hr : 0 < r) :
    EqOn (spherePoly a r) 0 (frontier (coord n '' ball a r)) := by
  change EqOn _ _ (frontier ((coord n).toHomeomorph '' ball a r))
  rw [← Homeomorph.image_frontier,frontier_ball a hr.ne']
  rintro _ ⟨y,hy,rfl⟩
  change spherePoly a r (coord n y) = 0
  rw [sphere_eval,mem_sphere.mp hy,sub_self]

theorem unique_zero (hn : 1 ≤ n) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ContDiff ℝ 2 u) (hf : F 1 u = 0) (ht : EqOn u 0 (frontier D)) :
    EqOn u 0 (closure D) := by
  have hzero : F 1 (0 : Point n → ℝ) = 0 := by
    ext x
    simp [F,hessian,Sigma.sigma_one,Matrix.trace]
  exact TW10.uniqueness le_rfl hn ho hb hu.continuous.continuousOn continuousOn_const
    hu.contDiffOn contDiffOn_const (fun x _ => admissible (by rw [hf]; exact le_rfl))
    (fun x _ => admissible (by rw [hzero]; exact le_rfl))
    (fun _ _ => congrFun hf _) (fun _ _ => congrFun hzero _) ht (fun _ _ => rfl)

theorem solve_poly (hn : 1 ≤ n) (a : TW2.Space n) {r : ℝ} (hr : 0 < r)
    (hu : u ∈ P n m) : ∃ p : Point n → ℝ, ContDiff ℝ 2 p ∧ F 1 p = u ∧
      EqOn p 0 (frontier (coord n '' ball a r)) := by
  let q := spherePoly a r
  have hq : q ∈ P n 2 := sphere_degree a r
  have ht (f : Point n → ℝ) : EqOn (f * q) 0 (frontier (coord n '' ball a r)) := by
    intro x hx
    change f x * spherePoly a r x = 0
    rw [sphere_frontier a hr hx]
    exact mul_zero _
  have hsurj : Function.Surjective (operator m hq) := by
    apply LinearMap.injective_iff_surjective.mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hF : F 1 (f.val * q) = 0 := congrArg Subtype.val hf
    have he := unique_zero hn (open_ball a r) (bounded_ball a r)
      (analytic (P_mul f.property hq)).contDiff hF (ht f.val)
    apply Subtype.ext
    refine (analytic f.property).eq_of_eventuallyEq analyticOnNhd_const (z₀ := coord n a) ?_
    filter_upwards [(open_ball a r).mem_nhds (mem_image_of_mem (coord n) (mem_ball_self hr))] with x hx
    have hm : f.val x * q x = 0 := he (subset_closure hx)
    refine (mul_eq_zero.mp hm).resolve_right ?_
    obtain ⟨y,hy,rfl⟩ := hx
    dsimp only [q]
    rw [sphere_eval]
    exact (sub_neg.mpr (pow_lt_pow_left₀ (mem_ball.mp hy) dist_nonneg (by norm_num : 2 ≠ 0))).ne
  obtain ⟨f,hf⟩ := hsurj ⟨u,hu⟩
  exact ⟨f.val * q,(analytic (P_mul f.property hq)).contDiff,congrArg Subtype.val hf,ht f.val⟩


theorem trace_zero (ho : IsOpen D) (hb : Bornology.IsBounded D) (hu : Continuous u)
    (ht : EqOn u 0 (frontier D)) :
    Tendsto (fun y : D => u y.val) (cocompact D) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := closure D ∩ {x | ε ≤ dist (u x) 0}
  have hc : IsCompact K :=
    hb.isCompact_closure.inter_right (isClosed_le continuous_const (hu.dist continuous_const))
  have hi : K ⊆ D := by
    intro x hx
    by_contra hn
    have hh : x ∈ frontier D := by rw [ho.frontier_eq]; exact ⟨hx.1,hn⟩
    have he : u x = 0 := ht hh
    have : ε ≤ dist (u x) 0 := hx.2
    rw [he,dist_self] at this
    exact hε.not_ge this
  apply mem_cocompact.mpr
  refine ⟨(Subtype.val : D → Point n) ⁻¹' K,?_,?_⟩
  · rwa [IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hi]
  · intro x hx
    change dist (u x.val) 0 < ε
    exact lt_of_not_ge fun h => hx ⟨subset_closure x.property,h⟩

/-- The polynomial Dirichlet problem with arbitrary boundary polynomial g.
First solve for f − Δg with zero boundary values and then add g. -/
theorem solve (hn : 1 ≤ n) (a : TW2.Space n) {r : ℝ} (hr : 0 < r)
    {f g : Point n → ℝ} {m l : ℕ} (hf : f ∈ P n m) (hg : g ∈ P n l) :
    ∃ p : Point n → ℝ, ContDiff ℝ 2 p ∧ F 1 p = f ∧
      Tendsto (fun y : coord n '' ball a r => p y.val - g y.val)
        (cocompact (coord n '' ball a r)) (𝓝 0) := by
  have hΔ : F 1 g ∈ P n l := laplace_mem (P_mono (Nat.le_add_right l 2) hg)
  have h : f - F 1 g ∈ P n (max m l) :=
    (P n _).sub_mem (P_mono (le_max_left _ _) hf) (P_mono (le_max_right _ _) hΔ)
  obtain ⟨u,hu,he,ht⟩ := solve_poly hn a hr h
  have hg' : ContDiff ℝ 2 g := (analytic hg).contDiff
  refine ⟨u + g,hu.add hg',?_,?_⟩
  · rw [lap_add hu hg',he,sub_add_cancel]
  · simp only [Pi.add_apply,add_sub_cancel_right]
    exact trace_zero (open_ball a r) (bounded_ball a r) hu.continuous ht

end Hessian.Verified.Poisson
