import ExistObstacleUpper

/-! On the free set we can raise a strict lower test. A finite maximum of
competitors dominates the raised test on the boundary of a small ball. -/
open Filter Topology Set Metric
noncomputable section
namespace Hessian.Verified.Obstacle
variable {n k : ℕ} {O b u w : Point n → ℝ}

/- The strict perturbation used for the normalized Perron problem. -/
private theorem decrease_diagonal (hkn : k ≤ n) {φ : Point n → ℝ} {x : Point n}
    (hφ : ContDiffAt ℝ 2 φ x) (ha : Chain.Admissible k (hessian φ x))
    (hgt : 1 < F k φ x) :
    ∃ t : ℝ, t < 0 ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y ∧
      Chain.Admissible k (hessian φ y + t • 1) ∧ 1 ≤ sigma k (hessian φ y + t • 1) := by
  have hs (j : ℕ) : Continuous (sigma j : Mat n → ℝ) := by
    simp_rw [funext (Sigma.sigma_eq j (n := n))]
    exact MatrixPart.continuous_sigma j
  have ht (j : ℕ) : Continuous (fun t : ℝ => sigma j (hessian φ x + t • 1)) :=
    (hs j).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Icc 1 k, 0 < sigma j (hessian φ x + t • 1) := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun j hj => ?_
    apply continuousAt_const.eventually_lt (ht j).continuousAt
    rw [zero_smul, add_zero]
    exact Reg.strict_lower_sigma hkn ha (zero_lt_one.trans hgt) hj.1 hj.2
  have hstrict : ∀ᶠ t : ℝ in 𝓝 0, 1 < sigma k (hessian φ x + t • 1) := by
    apply continuousAt_const.eventually_lt (ht k).continuousAt
    rw [zero_smul, add_zero]
    exact hgt
  obtain ⟨t,ht',hp,he⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (hpos.and hstrict)).exists
  have hc (j : ℕ) : ContinuousAt (fun y : Point n => sigma j (hessian φ y + t • 1)) x :=
    (hs j).continuousAt.comp ((continuous_hess hφ).add continuousAt_const)
  have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ Icc 1 k, 0 < sigma j (hessian φ y + t • 1) :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun j hj =>
      continuousAt_const.eventually_lt (hc j) (hp j hj)
  refine ⟨t,ht',?_⟩
  filter_upwards [hφ.eventually (by norm_num),hall,
    continuousAt_const.eventually_lt (hc k) he] with y hy hyj hye
  refine ⟨hy,⟨?_,fun j hj hjk => (hyj j ⟨hj,hjk⟩).le⟩,hye.le⟩
  have hsym : (hessian φ y).IsSymm := by
    ext i j
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  exact hsym.add (Matrix.isSymm_one.smul _)

/-- A continuous strict lower bound on a compact set is dominated by a
single competitor, using compactness and closure under finite maxima. -/
theorem dominate (hb : Competitor k O b) {K : Set (Point n)} (hc : IsCompact K)
    (hw : ∀ x ∈ K, ContinuousAt w x) (hle : ∀ x ∈ K, w x < roof k O x) :
    ∃ v, Competitor k O v ∧ ∀ x ∈ K, w x ≤ v x := by
  apply hc.induction_on (p := fun S => ∃ v, Competitor k O v ∧ ∀ x ∈ S, w x ≤ v x)
  · exact ⟨b,hb,fun _ hx => False.elim hx⟩
  · rintro _ _ hsub ⟨v,hv,hve⟩
    exact ⟨v,hv,fun x hx => hve x (hsub hx)⟩
  · rintro _ _ ⟨a,ha,ha'⟩ ⟨d,hd,hd'⟩
    refine ⟨a ⊔ d,ha.sup hd,?_⟩
    rintro x (hx|hx)
    · exact (ha' x hx).trans le_sup_left
    · exact (hd' x hx).trans le_sup_right
  · intro x hx
    obtain ⟨v,hv,hv'⟩ := near hb x _ (hle x hx)
    refine ⟨{y | w y < v y},mem_nhdsWithin_of_mem_nhds ?_,v,hv,fun _ hy => le_of_lt hy⟩
    exact (hw x hx).eventually_lt hv.cont.continuousAt hv'

theorem insert (hu : Competitor k O u) {x : Point n} {r : ℝ} (hr : 0 < r)
    (hw : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 w y)
    (ha : ∀ y ∈ ball x r, UnitCone k (hessian w y))
    (hle : ∀ y ∈ ball x r, w y ≤ O y)
    (hbd : ∀ y ∈ sphere x r, w y ≤ u y) :
    w x ≤ roof k O x := by
  classical
  let v := (ball x r).piecewise (fun y => max (u y) (w y)) u
  have eq (y : Point n) (hy : y ∈ ball x r) : v y = max (u y) (w y) := by simp [v,hy]
  have le (y : Point n) : u y ≤ v y := by
    by_cases h : y ∈ ball x r
    · rw [eq y h]
      exact le_max_left _ _
    · simp [v,h]
  have ge (y : Point n) (hy : y ∈ ball x r) : w y ≤ v y :=
    (le_max_right _ _).trans_eq (eq y hy).symm
  have hv : Competitor k O v := by
    refine ⟨?_,?_,?_⟩
    · apply continuous_piecewise
      · rw [frontier_ball _ hr.ne']
        exact fun y hy => max_eq_left (hbd y hy)
      · rw [closure_ball _ hr.ne']
        exact hu.cont.continuousOn.sup
          (show ContinuousOn w (closedBall x r) from
            fun y hy => (hw y hy).continuousAt.continuousWithinAt)
      · exact hu.cont.continuousOn
    · intro y
      by_cases h : y ∈ ball x r
      · rw [eq _ h]
        exact max_le (hu.le y) (hle _ h)
      · simpa [v,h] using hu.le y
    · intro y
      by_cases h : u y = v y
      · exact (hu.touch y).of_touch h (Eventually.of_forall le)
      have hy : y ∈ ball x r := by
        by_contra hn
        exact h (by simp [v,hn])
      have he : w y = v y := by
        rw [eq _ hy] at h ⊢
        rcases le_total (u y) (w y) with l|l
        · exact (max_eq_right l).symm
        · exact (h (max_eq_left l).symm).elim
      exact ⟨w,hw y (ball_subset_closedBall hy),ha y hy,he,
        eventually_of_mem (isOpen_ball.mem_nhds hy) ge⟩
  exact (ge x (mem_ball_self hr)).trans (hv.below x)

/-- If the obstacle does not bind, no lower test can have density
strictly greater than one. -/
theorem lower (hkn : k ≤ n) (hb : Competitor k O b) (hO : Continuous O)
    (x : Point n) (hx : roof k O x < O x)
    (φ : Point n → ℝ) (hφ : ContDiffAt ℝ 2 φ x)
    (hm : IsLocalMin (roof k O - φ) x) (ha : Chain.Admissible k (hessian φ x)) :
    F k φ x ≤ 1 := by
  by_contra! hgt
  obtain ⟨t,ht,he⟩ := decrease_diagonal hkn hφ ha hgt
  let p := φ + shift x t
  let d := (O x - roof k O x)/2
  have hd : 0 < d := by unfold d; linarith
  have hp : ContDiffAt ℝ 2 p x := hφ.add (shift_smooth x t).contDiffAt
  have hbelow : ∀ᶠ y in 𝓝 x, p y + (roof k O x - φ x + d) < O y := by
    apply (hp.continuousAt.add continuousAt_const).eventually_lt hO.continuousAt
    simp only [p,Pi.add_apply,shift_self]
    unfold d
    linarith
  have hmin : ∀ᶠ y in 𝓝 x, roof k O x - φ x ≤ roof k O y - φ y := hm
  obtain ⟨r,hr,hlocal⟩ := nhds_basis_closedBall.mem_iff.mp (hbelow.and (hmin.and he))
  let s := min d (-t/4*r^2)
  have hs : 0 < s := lt_min hd (mul_pos (div_pos (neg_pos.mpr ht) (by norm_num))
    (sq_pos_of_pos hr))
  let c := roof k O x - φ x + s
  let q := fun y => p y + c
  have hc (y : Point n) (hy : y ∈ closedBall x r) : ContDiffAt ℝ 2 q y :=
    (((hlocal hy).2.2.1).add (shift_smooth x t).contDiffAt).add contDiffAt_const
  have hbound (y : Point n) (hy : y ∈ sphere x r) : q y < roof k O y := by
    have hdiff := (hlocal (sphere_subset_closedBall hy)).2.1
    have he : ‖y+ -x‖ = r := by rw [← sub_eq_add_neg,← dist_eq_norm,mem_sphere.mp hy]
    have hsq := sq_le (y+ -x)
    rw [he] at hsq
    have hn : t * Quadratic.normSq (y+ -x) ≤ t * r^2 := by
      exact mul_le_mul_of_nonpos_left hsq ht.le
    have hs' : s ≤ -t/4*r^2 := min_le_right _ _
    simp only [q,p,Pi.add_apply,shift,Quadratic.q,c]
    linarith [mul_neg_of_neg_of_pos ht (sq_pos_of_pos hr)]
  obtain ⟨v,hv,hv'⟩ := dominate hb (isCompact_sphere x r)
    (fun y hy => (hc y (sphere_subset_closedBall hy)).continuousAt) hbound
  have htest (y : Point n) (hy : y ∈ ball x r) : UnitCone k (hessian q y) := by
    obtain ⟨hφy,ha',hgt'⟩ := (hlocal (ball_subset_closedBall hy)).2.2
    unfold q
    rw [hess_const,shift_hess hφy]
    exact ⟨ha',hgt'⟩
  have hq (y : Point n) (hy : y ∈ ball x r) : q y ≤ O y := by
    have hl := (hlocal (ball_subset_closedBall hy)).1
    have hs' : s ≤ d := min_le_left _ _
    unfold q c
    linarith
  have hle := insert hv hr hc htest hq hv'
  simp only [q,p,Pi.add_apply,shift_self,c] at hle
  linarith

end Hessian.Verified.Obstacle
