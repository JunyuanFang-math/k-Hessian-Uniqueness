import Hessian.UnitProjectionMap
import Hessian.LipCost

/-! The second derivative test along the direction joining a point to a
maximizer of the penalized supremum. -/
open Metric Matrix Filter Topology
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => Space ι

private theorem direction_bound {h : Y → ℝ} {y e : Y} (hh : ContDiffAt ℝ 2 h y)
    (he : ‖e‖ = 1) {L B : ℝ}
    (ht : ∀ᶠ t : ℝ in 𝓝 0, h (y + t • e) - h y ≤ L*t - B*t^2) :
    coeffs e ⬝ᵥ (D2 h y *ᵥ coeffs e) ≤ -(2*B) := by
  rw [coeffs_form]
  by_contra! hbad
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hbad) (2 : ℝ)
  have hc : Tendsto (fun t : ℝ => y + t • e) (𝓝 0) (𝓝 y) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const e).const_add y
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have hpair := ht.and (hc.eventually
    (Approx.taylor_bound (show ContDiffAt ℝ 2 (-h) y from hh.neg) hε))
  obtain ⟨t,ht',⟨h₁,h₂⟩,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and
    ((hpair.and (hn.eventually hpair)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  change 0 < t at ht'
  have hd : fderiv ℝ (-h) = -fderiv ℝ h := funext fun _ => fderiv_neg
  simp only [hd, fderiv_neg, neg_apply, Pi.neg_apply, add_sub_cancel_left, map_smul,
    smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,he] at h₂ h₄
  have hx := mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos ht')
  linarith only [h₁,h₂,h₃,h₄,hx]

variable {R M J θ d : ℝ}

omit [DecidableEq ι] in
private theorem cost_branch {x : Y} (hR : 0 < R) (hM : 0 < M) (hJ : 0 < J) (hJθ : J * θ < 1/2)
    (hx : x ∈ ball (0 : Y) R) (hd : 0 < d) (hs : d ≤ θ * (R * chi R x)) :
    0 < bend R M J x ∧ ∀ᶠ t : ℝ in 𝓝 0, cost R M J x (d+t) =
      weight R M x * (d+t) - bend R M J x * (d+t)^2 := by
  have hv : 0 < chi R x := by
    rw [chi, sub_pos,div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by simpa using mem_ball.mp hx) (norm_nonneg _) (by norm_num)
  have hw : 0 < weight R M x := by unfold weight; positivity
  have hb : 0 < bend R M J x := by unfold bend; positivity
  have hl : bend R M J x * d < weight R M x / 2 := by
    calc
      _ ≤ bend R M J x * (θ * (R * chi R x)) := mul_le_mul_of_nonneg_left hs hb.le
      _ = J * θ * weight R M x := by unfold bend; field_simp
      _ < 1/2 * weight R M x := mul_lt_mul_of_pos_right hJθ hw
      _ = _ := by ring
  refine ⟨hb,?_⟩
  have hlt : weight R M x * d / 2 < weight R M x * d - bend R M J x * d ^ 2 := by
    linarith only [mul_lt_mul_of_pos_right hl hd]
  have h₁ : Continuous (fun t : ℝ => weight R M x * (d+t) / 2) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => weight R M x * (d+t) - bend R M J x * (d+t)^2) :=
    by fun_prop
  filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt
    (x₀ := 0) (by simpa using hlt)] with t ht
  exact max_eq_right ht.le

theorem negative_direction {x y e : Y} {h : Y → ℝ} (hR : 0 < R) (hM : 0 < M) (hJ : 0 < J) (hJθ : J * θ < 1/2)
    (hx : x ∈ ball (0 : Y) R) (hy : y ∈ ball (0 : Y) (2*R)) (hd : 0 < d)
    (hs : d ≤ θ * (R * chi R x)) (he : ‖e‖ = 1) (hxy : y-x = d • e)
    (hh : ContDiffAt ℝ 2 h y)
    (hm : IsMaxOn (fun z => h z - cost R M J x (dist z x)) (closedBall 0 (2*R)) y) :
    0 < bend R M J x ∧ coeffs e ⬝ᵥ (D2 h y *ᵥ coeffs e) ≤ -(2*bend R M J x) := by
  obtain ⟨hb,hl⟩ := cost_branch hR hM hJ hJθ hx hd hs
  refine ⟨hb,direction_bound hh he (L := weight R M x - 2*bend R M J x*d) ?_⟩
  have hc : Tendsto (fun t : ℝ => y + t • e) (𝓝 0) (𝓝 y) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const e).const_add y
  have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < d + t :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt
      (by simpa using hd)
  filter_upwards [hl,ht,hc.eventually (isOpen_ball.mem_nhds hy)] with t hcost ht hy'
  have ht' : dist (y+t • e) x = d+t := by
    rw [dist_eq_norm,show y+t • e-x = y-x+t • e by abel, hxy, ← add_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, he,mul_one]
  have h' : dist y x = d := by
    rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos hd, he, mul_one]
  have hbound : h (y+t • e) - cost R M J x (dist (y+t • e) x) ≤
      h y - cost R M J x (dist y x) := hm (ball_subset_closedBall hy')
  have heq := hl.self_of_nhds
  simp only [add_zero] at heq
  rw [ht',h',hcost,heq] at hbound
  linarith only [hbound]

end Hessian.Reg.Perron
