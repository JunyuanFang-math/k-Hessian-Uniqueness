import Hessian.UnitContact
import Hessian.UnitStable

/-! Classical and viscosity solutions of the normalized Dirichlet problem.
A single classical solution suffices for comparison with all continuous
viscosity solutions, without a regularity assumption on the latter. -/
open Filter Metric Set Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- A classical solution is a viscosity solution. Interior smoothness and
continuity up to the boundary suffice. -/
theorem classical_solution (hk : 1 ≤ k) (hkn : k ≤ N) {f u : Y → ℝ} (hu : smooth k 1 u)
    (hb : ∀ x ∈ sphere (0 : Y) 1, u x = f x) (he : ∀ x ∈ ball (0 : Y) 1, op k u x = 1) :
    Solution k f u := by
  have hd (x : Y) (hx : x ∈ ball 0 1) : ContDiffAt ℝ 2 u x :=
    (hu.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
  exact ⟨hu.1, fun x hx _ => upper_contact hk hkn (hd x hx) ⟨hu.2.2 x hx,(he x hx).ge⟩,
    fun x hx _ => lower_contact hk hkn (hd x hx) (he x hx).le, hb⟩

/-- At a point of twice continuous differentiability, testing with the solution
itself recovers both admissibility and the equation. -/
theorem Solution.equation_at {f u : Y → ℝ} (h : Solution k f u) {x : Y}
    (hx : x ∈ ball (0 : Y) 1) (hd : ContDiffAt ℝ 2 u x) :
    Chain.Admissible k (D2 u x) ∧ op k u x = 1 := by
  have hm : IsLocalMax (u-u) x := by
    rw [sub_self]
    exact Eventually.of_forall fun _ => le_rfl
  have hn : IsLocalMin (u-u) x := by
    rw [sub_self]
    exact Eventually.of_forall fun _ => le_rfl
  obtain ⟨ha,hle⟩ := h.2.1 x hx u hd hm
  exact ⟨ha,le_antisymm (h.2.2.1 x hx u hd hn ha) hle⟩

theorem Solution.classical {f u : Y → ℝ} (h : Solution k f u)
    (hd : ContDiffOn ℝ ∞ u (ball (0 : Y) 1)) :
    smooth k 1 u ∧ (∀ x ∈ sphere (0 : Y) 1, u x = f x) ∧
      ∀ x ∈ ball (0 : Y) 1, op k u x = 1 := by
  have he (x : Y) (hx : x ∈ ball 0 1) :=
    h.equation_at hx ((hd.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))
  exact ⟨⟨h.1,hd,fun x hx => (he x hx).1⟩,h.2.2.2,fun x hx => (he x hx).2⟩

/-- Adding tI, t > 0, strictly increases the operator on its admissible branch. -/
theorem strict_shift {n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Mat n} (ha : Chain.Admissible k A) {t : ℝ} (ht : 0 < t) :
    Chain.Admissible k (A + t • (1 : Mat n)) ∧ sigma k A < sigma k (A + t • (1 : Mat n)) := by
  have hi : Chain.Admissible k (1 : Mat n) := by
    refine ⟨by simp,fun j _ _ => ?_⟩
    rw [Quadratic.sigma_one]
    positivity
  have hc := hi.smul ht.le
  have hp : 0 < sigma k (t • (1 : Mat n)) := by
    rw [Chain.sigma_smul,Quadratic.sigma_one]
    exact mul_pos (pow_pos ht _) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  exact ⟨ha.add hc (ConeAddition.mixed hkn),
    (lt_add_of_pos_right _ hp).trans_le (ConeAddition.mixed hkn _ _ ha hc k hk le_rfl)⟩

omit [DecidableEq ι] in
private theorem excess_contact {u v : Y → ℝ}
    (hu : ContinuousOn u (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (hb : ∀ x ∈ sphere (0 : Y) 1, u x ≤ v x)
    {x : Y} (hx : x ∈ closedBall 0 1) (hne : v x < u x) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ ball (0 : Y) 1,
      IsLocalMax (u - (v + bump 0 (-t))) y ∧ IsLocalMin (v - (u + bump 0 t)) y := by
  let t := u x - v x
  have ht : 0 < t := sub_pos.mpr hne
  let g := u - (v + bump 0 (-t))
  have hcont : ContinuousOn g (closedBall 0 1) :=
    hu.sub (hv.add (bump_smooth 0 (-t)).continuous.continuousOn)
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall 0 1).exists_isMaxOn ⟨x,hx⟩ hcont
  have hpos : 0 < g x := by
    simp only [g,Pi.sub_apply,Pi.add_apply,bump,sub_zero]
    have he : u x - v x = t := rfl
    linarith [mul_nonneg ht.le (sq_nonneg ‖x‖)]
  have hiy : y ∈ ball 0 1 := by
    rcases (mem_closedBall.mp hy).lt_or_eq with hl|he
    · exact mem_ball.mpr hl
    have hle := hb y (mem_sphere.mpr he)
    have hgy := hpos.trans_le (hmax hx)
    rw [dist_zero_right] at he
    simp [g,bump,he] at hgy
    linarith
  have hm := hmax.isLocalMax (closedBall_mem_nhds_of_mem hiy)
  refine ⟨t,ht,y,hiy,hm,?_⟩
  have hh : ∀ᶠ z in 𝓝 y, g z ≤ g y := hm
  filter_upwards [hh] with z hz
  simp only [g,Pi.sub_apply,Pi.add_apply,bump] at hz ⊢
  linarith

/-- A continuous viscosity subsolution lies below a classical supersolution
whenever the boundary values are ordered. -/
theorem Sub.le_classical (hk : 1 ≤ k) (hkn : k ≤ N) {u v : Y → ℝ}
    (hs : Sub k u) (hu : ContinuousOn u (closedBall 0 1))
    (hv : ContinuousOn v (closedBall 0 1))
    (hd : ∀ y ∈ ball (0 : Y) 1, ContDiffAt ℝ 2 v y)
    (he : ∀ y ∈ ball (0 : Y) 1, op k v y ≤ 1)
    (hb : ∀ y ∈ sphere (0 : Y) 1, u y ≤ v y) (x : Y) (hx : x ∈ closedBall 0 1) :
    u x ≤ v x := by
  by_contra! hne
  obtain ⟨t,ht,y,hy,hm,_⟩ := excess_contact hu hv hb hx hne
  obtain ⟨ha,hg⟩ := hs y hy (v + bump 0 (-t)) ((hd y hy).add (bump_smooth 0 (-t)).contDiffAt) hm
  have hlt := (strict_shift hk hkn ha ht).2
  rw [perturb_D2 (hd y hy),neg_smul,add_assoc,neg_add_cancel,add_zero] at hlt
  rw [op,perturb_D2 (hd y hy),neg_smul] at hg
  exact (he y hy).not_gt (hg.trans_lt hlt)

/-- Every admissible classical subsolution lies below a continuous viscosity
supersolution whenever the boundary values are ordered. -/
theorem Super.classical_le (hk : 1 ≤ k) (hkn : k ≤ N) {u v : Y → ℝ}
    (hs : Super k v) (hv : ContinuousOn v (closedBall 0 1))
    (hu : ContinuousOn u (closedBall 0 1))
    (hd : ∀ y ∈ ball (0 : Y) 1, ContDiffAt ℝ 2 u y)
    (he : ∀ y ∈ ball (0 : Y) 1, Chain.Admissible k (D2 u y) ∧ 1 ≤ op k u y)
    (hb : ∀ y ∈ sphere (0 : Y) 1, u y ≤ v y) (x : Y) (hx : x ∈ closedBall 0 1) :
    u x ≤ v x := by
  by_contra! hne
  obtain ⟨t,ht,y,hy,_,hm⟩ := excess_contact hu hv hb hx hne
  obtain ⟨ha,hg⟩ := he y hy
  obtain ⟨had,hlt⟩ := strict_shift hk hkn ha ht
  rw [← perturb_D2 (hd y hy) 0 t] at had hlt
  have hle := hs y hy _ ((hd y hy).add (bump_smooth 0 t).contDiffAt) hm had
  exact hle.not_gt (hg.trans_lt hlt)

/-- Any viscosity solution with the same boundary data as a classical solution
agrees with it on the entire closed ball. -/
theorem Solution.eq_classical (hk : 1 ≤ k) (hkn : k ≤ N) {f u p : Y → ℝ}
    (h : Solution k f u) (hp : smooth k 1 p)
    (hb : ∀ y ∈ sphere (0 : Y) 1, p y = f y)
    (he : ∀ y ∈ ball (0 : Y) 1, op k p y = 1) :
    EqOn u p (closedBall 0 1) := by
  have hd (x : Y) (hx : x ∈ ball 0 1) : ContDiffAt ℝ 2 p x :=
    (hp.2.1.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
  intro y hy
  exact le_antisymm
    (h.2.1.le_classical hk hkn h.1 hp.1 hd (fun z hz => (he z hz).le)
      (fun z hz => ((h.2.2.2 z hz).trans (hb z hz).symm).le) y hy)
    (h.2.2.1.classical_le hk hkn h.1 hp.1 hd (fun z hz => ⟨hp.2.2 z hz,(he z hz).ge⟩)
      (fun z hz => ((hb z hz).trans (h.2.2.2 z hz).symm).le) y hy)

/-- For a fixed continuous viscosity solution, classical solvability for its
trace is equivalent to interior smoothness of that same solution. -/
theorem Solution.regular_iff (hk : 1 ≤ k) (hkn : k ≤ N) {f u : Y → ℝ}
    (h : Solution k f u) :
    ContDiffOn ℝ ∞ u (ball 0 1) ↔
      ∃ p, smooth k 1 p ∧ (∀ y ∈ sphere (0 : Y) 1, p y = f y) ∧
        ∀ y ∈ ball (0 : Y) 1, op k p y = 1 := by
  constructor
  · exact fun hd => ⟨u,h.classical hd⟩
  · rintro ⟨p,hp,hb,he⟩
    exact hp.2.1.congr ((h.eq_classical hk hkn hp hb he).mono ball_subset_closedBall)

end Hessian.Reg.Perron
