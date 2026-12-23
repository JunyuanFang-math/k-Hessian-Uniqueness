import ExistPeanoContact

/-! Quantitative differentiability from two supporting planes. At a contact
of the trial function the subharmonicity condition forbids negative trace. -/
open Set Filter Metric Topology
open scoped NNReal
noncomputable section
namespace Hessian.Verified.Peano
variable {n : ℕ}
local notation "X" => Point n
local notation "L" => Point n →L[ℝ] ℝ

private theorem trace_neg (A : ℝ) (ha : 0 ≤ A) (p g : L) (c : ℝ)
    (x z : X) (hp : 0 < ‖p‖) {T t : ℝ} (he : T = 2 * ((n:ℝ)*(A+1)+1)*n^2)
    (ht : t = T/(2*‖p‖^2)) :
    sigma 1 (hessian (trial (form A t p) g c x) z) < 0 := by
  rw [trace_trial,ht,he]
  have hb := mul_le_mul_of_nonneg_left (sq_bound p)
    (show 0 ≤ ((n:ℝ)*(A+1)+1) by positivity)
  have hlt : (n:ℝ)*(A+1) < (2*((n:ℝ)*(A+1)+1)*n^2 / (2*‖p‖^2))*squares p := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [hb,sq_pos_of_pos hp]
  linarith

private theorem on_boundary {u : X → ℝ} {A : ℝ} {g : X → L}
    (hg : ∀ x y, u y - A*Q y ≤ u x - A*Q x + g x (y-x))
    (x y z : X) {p : L} (hp : p = g y - g x) {d : ℝ}
    (hd : d = u y - A*Q y + g y (x-y) - (u x - A*Q x))
    {t R : ℝ} (ht : 0 < t) (he : 2*t*(‖p‖*R) = 1)
    (hR : d < R^2) (hz : ‖z-x‖ = R) :
    u z - trial (form A t p) (slope A x (g x) p) (u x + d/2) x z < -(d/2) := by
  have hd0 : 0 ≤ d := by rw [hd]; exact sub_nonneg.mpr (hg y x)
  have hp1 : 2*t*(p (z-x))^2 ≤ |p (z-x)| := by
    have hub := p.le_opNorm (z-x)
    rw [hz,Real.norm_eq_abs] at hub
    have hh := (mul_le_mul_of_nonneg_left hub (show 0 ≤ 2*t by positivity)).trans_eq he
    have := mul_le_mul_of_nonneg_right hh (abs_nonneg (p (z-x)))
    rwa [mul_assoc,← sq,sq_abs,one_mul] at this
  have hp2 : u z - A*Q z ≤ u x - A*Q x + g x (z-x) + d + p (z-x) := by
    simp only [hp,sub_apply,hd,map_sub]
    have hy := hg y z
    rw [map_sub] at hy
    linarith
  have hq := Q_ge (z-x)
  rw [hz] at hq
  rw [trial_eq]
  rcases le_total 0 (p (z-x)) with h|h
  · rw [abs_of_nonneg h] at hp1
    linarith only [hp1,hq,hR,hd0,hg x z]
  · rw [abs_of_nonpos h] at hp1
    linarith only [hp1,hq,hR,hp2]

theorem lip_support {u : X → ℝ} {A : ℝ} {g : X → L} (hn : 1 ≤ n)
    (hu : Continuous u) (ha : 0 ≤ A)
    (hg : ∀ x y, u y - A*Q y ≤ u x - A*Q x + g x (y-x))
    (hsub : ∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x → 0 ≤ sigma 1 (hessian φ x)) :
    ∃ C : ℝ≥0, LipschitzWith C g := by
  let T := 2 * ((n:ℝ)*(A+1)+1)*n^2
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hT : 0 < T := by unfold T; positivity
  refine ⟨⟨T^2,sq_nonneg _⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let p := g y - g x
  rw [dist_comm,dist_eq_norm,dist_eq_norm]
  change ‖p‖ ≤ T^2 * ‖x-y‖
  by_contra! hgt
  have hp : 0 < ‖p‖ := lt_of_le_of_lt (by positivity) hgt
  let d := u y - A*Q y + g y (x-y) - (u x - A*Q x)
  let t := T / (2*‖p‖^2)
  let R := ‖p‖ / T
  have ht : 0 < t := by unfold t; positivity
  have hR : 0 < R := by unfold R; positivity
  have heq : 2*t*(‖p‖*R) = 1 := by unfold t R; field_simp
  have hd : d < R^2 := by
    have h1 : d ≤ p (x-y) := by
      unfold d p
      rw [sub_apply]
      have h := hg x y
      rw [← neg_sub x y,map_neg] at h
      linarith
    have h2 := (le_abs_self _).trans (show |p (x-y)| ≤ ‖p‖ * ‖x-y‖ by
      rw [← Real.norm_eq_abs]; exact p.le_opNorm _)
    apply lt_of_le_of_lt (h1.trans h2)
    unfold R
    rw [div_pow,lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hgt hp]
  let φ := trial (form A t p) (slope A x (g x) p) (u x + d/2) x
  have hφ : ContDiff ℝ 2 φ := trial_smooth _ _ _ _
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x R).exists_isMaxOn
    ⟨x,mem_closedBall_self hR.le⟩ (hu.sub hφ.continuous).continuousOn
  rcases (mem_closedBall.mp hz).lt_or_eq with hzi|hzb
  · have hl : IsLocalMax (u-φ) z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hzi)] with w hw
      exact hm (ball_subset_closedBall hw)
    exact (trace_neg A ha p _ _ x z hp (T := T) rfl (t := t) rfl).not_ge
      (hsub z φ hφ.contDiffAt hl)
  · rw [dist_eq_norm] at hzb
    have hbad : u z - φ z < -(d/2) := on_boundary hg x y z rfl rfl ht heq hd hzb
    have hh : u x - φ x ≤ u z - φ z := hm (mem_closedBall_self hR.le)
    have he : φ x = u x + d/2 := by simp [φ,trial]
    linarith

theorem slope_deriv {u : X → ℝ} {A : ℝ} {g : X → L}
    (hg : ∀ x y, u y - A*Q y ≤ u x - A*Q x + g x (y-x))
    (hc : Continuous g) (x : X) :
    HasFDerivAt (fun y => u y - A*Q y) (g x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun h => g (x+h) - g x) (𝓝 (0:X)) (𝓝 0) := by
    simpa only [Pi.sub_apply, Function.comp_apply,Pi.add_apply,add_zero,sub_self] using! (((hc.comp ((continuous_const (y := x)).add continuous_id')).sub
      (continuous_const (y := g x))).continuousAt.tendsto (x := (0:X)))
  filter_upwards [ht.norm.eventually_lt_const (show ‖(0:L)‖ < ε by simpa)] with h hh
  have hu := hg x (x+h)
  have hl := hg (x+h) x
  rw [add_sub_cancel_left] at hu
  rw [show x-(x+h) = -h by abel,map_neg] at hl
  have hs := (g (x+h) - g x).le_opNorm h
  rw [Real.norm_eq_abs, sub_apply] at hs
  have he := ((neg_le_abs _).trans hs).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  linarith

theorem lip_derivative {u : X → ℝ} {C : ℝ} (hn : 1 ≤ n) (hu : Continuous u)
    (hsemi : ∀ x h, u (x+h)+u (x-h)-2*u x ≤ C*‖h‖^2)
    (hsub : ∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x → 0 ≤ sigma 1 (hessian φ x)) :
    Differentiable ℝ u ∧ ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ u) := by
  let A := |C|
  obtain ⟨g,hg⟩ := upper_support hu hsemi (abs_nonneg C)
    (by linarith [le_abs_self C,abs_nonneg C])
  obtain ⟨K,hK⟩ := lip_support hn hu (abs_nonneg C) hg hsub
  let M := A • (B n + (B n).flip)
  have h (x : X) : HasFDerivAt u (g x + M x) x := by
    have hq : HasFDerivAt Q ((B n + (B n).flip) x) x :=
      (B n).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
    have hh := (slope_deriv hg hK.continuous x).add (hq.const_mul A)
    have he : (fun y => u y - A * Q y) + (fun y => A * Q y) = u := by
      ext y
      exact sub_add_cancel _ _
    rw [he] at hh
    exact hh
  refine ⟨fun x => (h x).differentiableAt,K + ‖M‖₊,?_⟩
  rw [show fderiv ℝ u = fun x => g x + M x from funext fun x => (h x).fderiv]
  exact hK.add M.lipschitzWith

end Hessian.Verified.Peano
