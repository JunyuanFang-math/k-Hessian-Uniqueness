import ExistenceResults

/-! The strong maximum principle used in the converse of Corollary 5.4.
At a zero of u, every smooth decreasing approximant has nonnegative
average on a fixed interior ball. Its positive part tends to zero there,
while its negative part increases. Thus all the approximants are
nonnegative on the ball. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Verified
open TW2Bridge

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

/-- The positive and negative parts on an interior ball. -/
private theorem nonneg_on_ball {x : TW2.Space n} {r : ℝ}
    {v : ℕ → TW2.Space n → ℝ} (hc : ∀ i, Continuous (v i))
    (hm : ∀ y ∈ ball x r, Antitone fun i => v i y)
    (hl : ∀ y ∈ ball x r, ∀ b : ℝ, 0 < b → ∀ᶠ i in atTop, v i y < b)
    (hi : ∀ i, 0 ≤ ∫ y in ball x r, v i y) :
    ∀ j, ∀ y ∈ ball x r, 0 ≤ v j y := by
  let D := ball x r
  let p := fun i y => max (v i y) 0
  have hint {f : TW2.Space n → ℝ} (hf : Continuous f) : IntegrableOn f D volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hp (i) : IntegrableOn (p i) D volume := hint ((hc i).max continuous_const)
  have ht : Tendsto (fun i => ∫ y in D, p i y) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict D) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (p 0)
      (fun i => (hp i).aestronglyMeasurable) (hp 0) ?_ ?_
    · intro i
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (hm _ hy (Nat.zero_le i)) le_rfl
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
        hb.trans_le (le_max_right _ _), ?_⟩
      exact fun b hb => (hl y hy b hb).mono fun _ h => max_lt h hb
  intro j y hy
  let q := fun z => max (-(v j z)) 0
  have hq : Continuous q := (hc j).neg.max continuous_const
  have hq0 : 0 ≤ q := fun _ => le_max_right _ _
  have hqint : (∫ z in D, q z) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop j] with i hi'
    have he : (∫ z in D, q z + v i z) ≤ ∫ z in D, p i z := by
      refine setIntegral_mono_on ((hint hq).add (hint (hc i))) (hp i) measurableSet_ball ?_
      intro z hz
      change max (-(v j z)) 0 + v i z ≤ max (v i z) 0
      rw [← max_add_add_right, zero_add]
      have hle : v i z ≤ v j z := hm z hz hi'
      have hsum : -v j z + v i z ≤ 0 := by linarith
      exact max_le (hsum.trans (le_max_right _ _)) (le_max_left _ _)
    rw [integral_add (hint hq) (hint (hc i))] at he
    exact (le_add_of_nonneg_right (hi i)).trans he
  have hae : q =ᵐ[volume.restrict D] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hq0) (hint hq)).mp
      (le_antisymm hqint (integral_nonneg hq0))
  have heq : q y = 0 :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball hq.continuousOn continuousOn_const hy
  exact neg_nonpos.mp ((le_max_left _ _).trans heq.le)

/-- A nonpositive k-convex function is strictly negative or vanishes
identically on the connected domain. -/
theorem negative_or_zero (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hu : Phi k u) (h0 : u ≤ 0) : (∀ x, u x < 0) ∨ u = 0 := by
  let _ : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp ho.2.1
  let S := u ⁻¹' Ici 0
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have hx' : 0 ≤ u x := hx
    let a := chart Ω x
    have ha : coord n a = x.val := (coord n).apply_symm_apply _
    have hV : coord n ⁻¹' Ω ∈ 𝓝 a :=
      (ho.1.preimage (coord n).continuous).mem_nhds (by simpa only [mem_preimage, ha] using x.property)
    obtain ⟨r,hr,hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
    let K := chart Ω ⁻¹' closedBall a r
    obtain ⟨f,hf,hcone,hm,hl⟩ := TW2.decreasing_approximation hk hkn ho.1 hu K
      (chart_compact ho.1 (isCompact_closedBall a r) hrΩ)
    let v := fun i => f i ∘ coord n
    have hc (i) : ContDiff ℝ 2 (v i) :=
      ((hf i).of_le (by simp)).comp (coord n).contDiff
    have hmem (y) (hy : y ∈ ball a r) :
        (⟨coord n y, hrΩ (ball_subset_closedBall hy)⟩ : Ω) ∈ K := by
      simpa only [K, mem_preimage, chart, ContinuousLinearEquiv.symm_apply_apply] using
        (ball_subset_closedBall hy)
    have hxK : x ∈ K := mem_closedBall_self hr.le
    have hi (i) : 0 ≤ ∫ y in ball a r, v i y := by
      have hxv : 0 ≤ v i a := by
        rw [show v i a = f i x.val by simp only [v, Function.comp_apply, ha]]
        apply EReal.coe_nonneg.mp
        apply hx'.trans
        apply le_of_tendsto (hl x hxK)
        exact (eventually_ge_atTop i).mono fun _ h => EReal.coe_le_coe (hm _ hxK h)
      refine (mul_nonneg measureReal_nonneg hxv).trans (TW2.average_lower a hr (hc i) ?_)
      intro y hy
      unfold v
      rw [F_comp]
      exact hcone i _ (hmem y hy) 1 le_rfl hk
    have hbound (y) (hy : y ∈ ball a r) (b : ℝ) (hb : 0 < b) :
        ∀ᶠ i in atTop, v i y < b := by
      have h := (hl _ (hmem _ hy)).eventually_lt_const ((h0 _).trans_lt (EReal.coe_pos.mpr hb))
      exact h.mono fun _ hi' => EReal.coe_lt_coe_iff.mp hi'
    have hpos := nonneg_on_ball (fun i => (hc i).continuous)
      (fun y hy => hm _ (hmem y hy)) hbound hi
    have hcont := (chartEmbed ho.1).continuous
    filter_upwards [hcont.continuousAt (ball_mem_nhds a hr)] with y hy
    change 0 ≤ u y
    apply ge_of_tendsto (hl y (ball_subset_closedBall hy))
    refine Eventually.of_forall fun i => EReal.coe_nonneg.mpr ?_
    simpa only [v,Function.comp_apply,chart,ContinuousLinearEquiv.apply_symm_apply] using hpos i _ hy
  by_cases hs : S.Nonempty
  · right
    have heq := IsClopen.eq_univ (s := S) ⟨hu.upper.isClosed_preimage 0, hopen⟩ hs
    exact funext fun x => le_antisymm (h0 x) (show x ∈ S by rw [heq]; exact mem_univ x)
  · left
    exact fun x => lt_of_not_ge fun hx => hs ⟨x,hx⟩

end Hessian.Verified
