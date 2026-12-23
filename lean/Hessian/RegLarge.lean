import Hessian.EstPhi
import Hessian.TW2Bridge
import Hessian.RegChart
import Hessian.RegPowerCone
import Hessian.RegPower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A radial barrier for the case 2k > n of Lemma 3.1. A maximum of the
penalized function away from the center would give an inadmissible upper test. -/
open Filter Topology Metric Set
noncomputable section
namespace Hessian.Reg
open TW2Bridge
variable {k n : ℕ} {u : FieldOn (univ : Set (Point n))}

/-- Transfer an upper test with an arbitrary additive constant back to
the coordinate domain. -/
private theorem contact (hu : PaperPhi k u) {x : TW2.Space n} {q : TW2.Space n → ℝ}
    (hq : ContDiffAt ℝ 2 q x) (hx : u (whole n x) ≠ ⊥)
    (hm : ∀ᶠ z in 𝓝 x, u (whole n z) + ↑(-q z) ≤ u (whole n x) + ↑(-q x)) :
    closedCone k (TW2.hess q x) := by
  let d := (u (whole n x)).toReal - q x
  let f := fun z : Point n => d + q ((coord n).symm z)
  have hf : ContDiffAt ℝ 2 f (coord n x) := by
    have hq' : ContDiffAt ℝ 2 q ((coord n).symm (coord n x)) := by simpa using hq
    exact contDiffAt_const.add (hq'.comp _ (coord n).symm.contDiff.contDiffAt)
  have he : u (whole n x) = ↑(f (coord n x)) := by
    simp only [f, d, ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]
    exact (EReal.coe_toReal (hu.noTop _) hx).symm
  have hbound : ∀ᶠ w in 𝓝 (whole n x), u w ≤ ↑(f w.val) := by
    rw [← (whole n).map_nhds_eq x, eventually_map]
    filter_upwards [hm] with z hz
    change u (whole n z) ≤ ↑(d + q ((coord n).symm (coord n z)))
    rw [ContinuousLinearEquiv.symm_apply_apply, ← sub_neg_eq_add, EReal.coe_sub]
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    refine hz.trans_eq ?_
    rw [show d = (u (whole n x)).toReal + (-q x) by rfl,
      EReal.coe_add, EReal.coe_toReal (hu.noTop _) hx]
  have h := hu.test (whole n x) f hf he hbound
  change closedCone k (hessian f (coord n x)) at h
  rw [← hess_comp, show f ∘ coord n = fun z => d + q z by ext; simp [f]] at h
  have hd : fderiv ℝ (fun z => d + q z) = fderiv ℝ q := funext fun _ => fderiv_const_add d
  simpa only [TW2.hess, hd] using h

private theorem power_excluded (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k)
    {β ε : ℝ} (hb : 0 < β) (hβ : β < 2 - (n:ℝ)/k) (hε : 0 < ε)
    {x y : TW2.Space n} (hxy : x ≠ y) :
    ¬ closedCone k (TW2.hess (fun z => ε * ‖z-y‖ ^ β) x) := by
  let g := fun z : TW2.Space n => ‖z-y‖ ^ β
  have hs : TW2.hess (ε • g) x = ε • TW2.hess g x := by
    simp only [TW2.hess, fderiv_const_smul_field]
    rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ g) ε]
    rfl
  change ¬ closedCone k (TW2.hess (ε • g) x)
  rw [hs, (radial_power β hxy).2, smul_smul]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hw : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  exact power_not_cone hk hkn hn hb hβ
    (mul_pos hε (mul_pos hb (Real.rpow_pos_of_pos hr _))) hw

private theorem power_bound (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k)
    (hu : PaperPhi k u) (su : ∀ x, u x < 0)
    {β ε : ℝ} (hb : 0 < β) (hβ : β < 2 - (n:ℝ)/k) (hε : 0 < ε) (x y : TW2.Space n) :
    u (whole n x) + ↑(-(ε * ‖x-y‖ ^ β)) ≤ u (whole n y) := by
  by_cases hx : u (whole n x) = ⊥
  · simp [hx]
  let q := fun z : TW2.Space n => ε * ‖z-y‖ ^ β
  let v := fun z => u (whole n z) + ↑(-q z)
  let a := (u (whole n x)).toReal + (-q x)
  have ha : v x = ↑a := by
    simp only [a, v, EReal.coe_add, EReal.coe_toReal (hu.noTop _) hx]
  have hq : Continuous q :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => .inr hb.le)
  have hv : UpperSemicontinuous v :=
    (hu.upper.comp (whole n).continuous).add'
      (continuous_coe_real_ereal.comp hq.neg).upperSemicontinuous
      (fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  obtain ⟨R, hR, hlarge⟩ := ((eventually_gt_atTop (dist x y)).and
    (((tendsto_rpow_atTop hb).const_mul_atTop hε).eventually (eventually_gt_atTop (-a)))).exists
  have hin : x ∈ closedBall y R := mem_closedBall.mpr hR.le
  obtain ⟨z,hz,hm⟩ := (hv.upperSemicontinuousOn _).exists_isMaxOn ⟨x,hin⟩ (isCompact_closedBall y R)
  have hd : (↑a : EReal) ≤ v z := ha.ge.trans (hm hin)
  have hfin : u (whole n z) ≠ ⊥ := by
    intro h
    simp [v, h] at hd
  have hint : z ∈ ball y R := by
    by_contra hn'
    have he := (mem_closedBall.mp hz).antisymm (le_of_not_gt (mt mem_ball.mpr hn'))
    have hle : (↑a : EReal) ≤ ↑(-q z) :=
      hd.trans (add_le_of_nonpos_left (su (whole n z)).le)
    have hr := EReal.coe_le_coe_iff.mp hle
    unfold q at hr
    rw [← dist_eq_norm, he] at hr
    exact (not_lt_of_ge (le_neg.mp hr)) hlarge
  have hzy : z = y := by
    by_contra h
    have hs : ContDiffAt ℝ 2 q z := contDiffAt_const.mul (radial_power β h).1
    apply power_excluded hk hkn hn hb hβ hε h (contact hu hs hfin ?_)
    filter_upwards [isOpen_ball.mem_nhds hint] with w hw
    exact hm (ball_subset_closedBall hw)
  subst z
  simpa only [v, q, sub_self, norm_zero, Real.zero_rpow hb.ne', mul_zero, neg_zero,
    EReal.coe_zero, add_zero] using (show v x ≤ v y from hm hin)

/-- In the supercritical range every strictly negative entire k-convex
function is a finite negative constant. -/
theorem constant_large (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k)
    (hu : PaperPhi k u) (su : ∀ x, u x < 0) :
    ∃ a : ℝ, a < 0 ∧ ∀ x, u x = ↑a := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < 2 - (n : ℝ)/k := sub_pos.mpr ((div_lt_iff₀ hk').mpr (by exact_mod_cast hn))
  obtain ⟨β,hb,hβ⟩ := exists_between ha
  have hle (x y : (univ : Set (Point n))) : u x ≤ u y := by
    obtain ⟨x,rfl⟩ := (whole n).surjective x
    obtain ⟨y,rfl⟩ := (whole n).surjective y
    by_cases hx : u (whole n x) = ⊥
    · rw [hx]
      exact bot_le
    have hc : Continuous (fun ε : ℝ =>
        (↑((u (whole n x)).toReal + -(ε * ‖x-y‖ ^ β)) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have ht := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    simp only [zero_mul, neg_zero, add_zero, EReal.coe_toReal (hu.noTop _) hx] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [EReal.coe_add, EReal.coe_toReal (hu.noTop _) hx]
    exact power_bound hk hkn hn hu su hb hβ hε x y
  obtain ⟨z,_,hz⟩ := hu.proper (whole n 0)
  have he := EReal.coe_toReal (hu.noTop z) hz
  exact ⟨(u z).toReal, EReal.coe_neg'.mp (he.trans_lt (su z)),
    fun x => ((hle x z).antisymm (hle z x)).trans he.symm⟩

end Hessian.Reg
