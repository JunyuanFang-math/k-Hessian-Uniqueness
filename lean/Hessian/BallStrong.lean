import Hessian.RegEntire

/-! The strong maximum principle for nonpositive admissible representatives
on the whole space. The radial average is taken at the point of maximum. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Reg

variable {n k : ℕ}
local notation "X" => TW2.Space n
local notation "D" => closedBall (0 : TW2.Space n) 1
local notation "Ω" => (Set.univ : Set (Point n))

private theorem weight_at_zero (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < TW2.transition.q r (0 : TW2.Space n) := by
  obtain ⟨a,ha,hd⟩ := exists_deriv_eq_slope TW2.transition.ψ zero_lt_one
    TW2.transition.smooth.continuous.continuousOn
    (TW2.transition.smooth.differentiable one_ne_zero).differentiableOn
  have hda : deriv TW2.transition.ψ a = 1 := by
    simpa only [TW2.transition,Real.smoothTransition.one,Real.smoothTransition.zero,
      sub_zero,div_one] using hd
  refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha.1, Real.sqrt_le_one.mpr ha.2.le, ?_⟩
  norm_num [Growth.Cut.q, Real.sq_sqrt ha.1.le, hda]

/-- A vanishing weighted average forces vanishing of the representative
wherever the weight is strictly positive inside the integration ball. -/
private theorem zero_on_weight {u : FieldOn Ω} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Phi k u) (hn : u ≤ 0) {x : X} (hx : u (whole n x) = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℝ} (ht : 0 < t)
    {z : X} (hz : z ∈ ball 0 1) (hw : 0 < TW2.transition.q r z) :
    u (whole n (x + t • z)) = 0 := by
  let f := realPart u
  have hf : ∀ᵐ y ∂volume, u (whole n y) = (f y : EReal) := realPart_ae hk hu
  have hi := integrable hk hu hf
  have hl := mean_lower hk hkn hu hf hi hr hr1 x (hx.trans EReal.coe_zero.symm) ht
  rw [mul_zero] at hl
  let g := fun y : X => TW2.transition.q r y * f (x + t • y)
  have hg : g ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [ae_restrict_of_ae (scaled_ae hf x ht)] with y hy
    exact mul_nonpos_of_nonneg_of_nonpos (TW2.weight_nonneg r y)
      (EReal.coe_nonpos.mp (hy.symm.le.trans (hn _)))
  have he : (fun y => -g y) =ᵐ[volume.restrict D] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (wt_integrable hi r x ht).neg).mp ?_
    · exact hg.mono fun y h => neg_nonneg.mpr h
    · change (∫ y in D, -g y) = 0
      rw [integral_neg, neg_eq_zero]
      exact le_antisymm (integral_nonpos_of_ae hg) hl
  refine le_antisymm (hn _) (le_of_not_gt ?_)
  intro hneg
  have h₁ : ∀ᶠ y : X in 𝓝 z, 0 < TW2.transition.q r y :=
    (TW2.transition.cq r).continuousAt.eventually (lt_mem_nhds hw)
  have h₂ : ∀ᶠ y : X in 𝓝 z, u (whole n (x + t • y)) < 0 :=
    ((hu.upper.comp ((whole n).continuous.comp
      (show Continuous (fun y : X => x + t • y) by fun_prop))).isOpen_preimage 0).mem_nhds hneg
  have h₃ : ∀ᶠ y : X in 𝓝 z, y ∈ D :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ h => ball_subset_closedBall h
  obtain ⟨S,hS,hs⟩ := (h₃.and (h₁.and h₂)).exists_mem
  have hp := Measure.measure_pos_of_mem_nhds volume hS
  obtain ⟨y,hy,he',hf'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (((ae_restrict_iff' measurableSet_closedBall).mp he).and (scaled_ae hf x ht)
      |> ae_restrict_of_ae)
  obtain ⟨hyD,hyw,hyu⟩ := hs y hy
  rw [hf'] at hyu
  have hgy := mul_neg_of_pos_of_neg hyw (EReal.coe_neg'.mp hyu)
  exact hgy.ne (neg_eq_zero.mp (he' hyD))

theorem strong_zero_whole (hk : 1 ≤ k) (hkn : k ≤ n) {u : FieldOn Ω}
    (hu : Phi k u) (hn : u ≤ 0) (x : Ω) (hx : u x = 0) : u = 0 := by
  obtain ⟨a,rfl⟩ := (whole n).surjective x
  obtain ⟨r,hr,hr1,hw⟩ := weight_at_zero n
  funext y
  obtain ⟨b,rfl⟩ := (whole n).surjective y
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (b-a)) atTop (𝓝 (0 : X)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (b-a)
  obtain ⟨t,ht',hz,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((ht.eventually (ball_mem_nhds _ zero_lt_one)).and
      (ht.eventually ((TW2.transition.cq r).continuousAt.eventually (lt_mem_nhds hw))))).exists
  have h := zero_on_weight hk hkn hu hn hx hr hr1 ht' hz hq
  rwa [smul_inv_smul₀ ht'.ne', add_sub_cancel] at h

theorem strong_zero {ι : Type*} [Fintype ι] (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card (Unit ⊕ ι)) {u : FieldOn (Conditional.Space ι)}
    (hu : admissible k u) (hn : u ≤ 0) (x : Conditional.Space ι) (hx : u x = 0) : u = 0 := by
  obtain ⟨x,rfl⟩ := (spaceChart ι).surjective x
  have h := strong_zero_whole hk hkn (u := u ∘ spaceChart ι) hu (fun y => hn _) x hx
  funext y
  obtain ⟨y,rfl⟩ := (spaceChart ι).surjective y
  exact congrFun h y

end Hessian.Reg
