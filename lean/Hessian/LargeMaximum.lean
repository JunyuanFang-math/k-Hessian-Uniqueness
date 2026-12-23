import Hessian.RegLarge
import Hessian.EstIdentities

/-! The maximum inequality for 2k > n on arbitrary open sets. A radial
upper test rules out a pole at the center of every interior ball. Only
the absence of poles is needed here, so a full Hölder estimate is unnecessary. -/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace Hessian.Verified
open TW2Bridge Reg

variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

/-- An upper contact in Euclidean coordinates gives a viscosity test on
the open domain, with the contact value included in the constant. -/
private theorem chart_contact (hu : PaperPhi k u) {x : Ω} {q : TW2.Space n → ℝ}
    (hq : ContDiffAt ℝ 2 q (chart Ω x)) (hx : u x ≠ ⊥)
    (hm : ∀ᶠ z in 𝓝 x, u z + ↑(-q (chart Ω z)) ≤ u x + ↑(-q (chart Ω x))) :
    closedCone k (TW2.hess q (chart Ω x)) := by
  let d := (u x).toReal - q (chart Ω x)
  let f := fun z : Point n => d + q ((coord n).symm z)
  have hf : ContDiffAt ℝ 2 f x.val :=
    contDiffAt_const.add (hq.comp x.val (coord n).symm.contDiff.contDiffAt)
  have he : u x = ↑(f x.val) := by
    change u x = ↑((u x).toReal - q (chart Ω x) + q (chart Ω x))
    rw [sub_add_cancel, EReal.coe_toReal (hu.noTop _) hx]
  have hbound : ∀ᶠ w in 𝓝 x, u w ≤ ↑(f w.val) := by
    filter_upwards [hm] with z hz
    change u z ≤ ↑(d + q (chart Ω z))
    rw [← sub_neg_eq_add, EReal.coe_sub]
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    refine hz.trans_eq ?_
    rw [show d = (u x).toReal + (-q (chart Ω x)) by rfl,
      EReal.coe_add, EReal.coe_toReal (hu.noTop _) hx]
  have h := hu.test x f hf he hbound
  have ht := hess_comp f (chart Ω x)
  rw [show coord n (chart Ω x) = x.val from (coord n).apply_symm_apply _,
    show f ∘ coord n = fun z => d + q z by ext; simp [f]] at ht
  have hd : fderiv ℝ (fun z => d + q z) = fderiv ℝ q :=
    funext fun _ => fderiv_const_add d
  rw [← ht] at h
  simpa only [TW2.hess, hd] using h

private theorem chart_power_excluded (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k)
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

/-- The penalty is chosen after a finite interior value is known. The
penalized function has a finite maximum and is strictly smaller on the
boundary than at this interior point. -/
theorem no_poles_large (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k) (hΩ : IsOpen Ω)
    (hu : Phi k u) (y : Ω) : u y ≠ ⊥ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < 2 - (n:ℝ)/k := sub_pos.mpr ((div_lt_iff₀ hk').mpr (by exact_mod_cast hn))
  obtain ⟨β,hβ,hβ'⟩ := exists_between ha
  let w := chart Ω y
  have hw : w ∈ coord n ⁻¹' Ω := by
    simpa only [w,chart,mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using y.property
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hΩ.preimage (coord n).continuous).mem_nhds hw)
  let K := chart Ω ⁻¹' closedBall w R
  let U := chart Ω ⁻¹' ball w R
  have hK : IsCompact K := chart_compact hΩ (isCompact_closedBall w R) hsub
  have hU : IsOpen U := isOpen_ball.preimage (chartEmbed hΩ).continuous
  have hy : y ∈ U := by
    change w ∈ ball w R
    exact mem_ball_self hR
  have hin : U ⊆ K := preimage_mono ball_subset_closedBall
  obtain ⟨x,hx,hfin⟩ := hu.proper U hU ⟨y,hy⟩
  obtain ⟨C,hC⟩ := Approx.compact_upper hu (hK.image continuous_subtype_val)
    (Subtype.coe_image_subset _ _)
  have hxr : ‖chart Ω x - w‖ < R := by
    rw [← dist_eq_norm]
    exact mem_ball.mp hx
  have hgap : 0 < R ^ β - ‖chart Ω x - w‖ ^ β :=
    sub_pos.mpr (Real.rpow_lt_rpow (norm_nonneg _) hxr hβ)
  obtain ⟨ε,hε⟩ := exists_gt (max ((C - (u x).toReal) / (R ^ β - ‖chart Ω x - w‖ ^ β)) 0)
  have hε' : 0 < ε := (le_max_right _ _).trans_lt hε
  have hbar : C - (u x).toReal < ε * (R ^ β - ‖chart Ω x - w‖ ^ β) :=
    (div_lt_iff₀ hgap).mp ((le_max_left _ _).trans_lt hε)
  let q := fun z : TW2.Space n => ε * ‖z-w‖ ^ β
  let b := fun z : Ω => u z + ↑(-q (chart Ω z))
  have hq : Continuous q :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => .inr hβ.le)
  have hb : UpperSemicontinuous b :=
    hu.upper.add'
      (continuous_coe_real_ereal.comp (hq.comp (chartEmbed hΩ).continuous).neg).upperSemicontinuous
      (fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  obtain ⟨z,hz,hm⟩ := (hb.upperSemicontinuousOn K).exists_isMaxOn ⟨x,hin hx⟩ hK
  have hlo : (↑((u x).toReal + (-q (chart Ω x))) : EReal) ≤ b z := by
    rw [EReal.coe_add,EReal.coe_toReal (hu.noTop x) hfin]
    exact hm (hin hx)
  have hzfin : u z ≠ ⊥ := by
    intro he
    simp [b,he] at hlo
  have hzU : z ∈ U := by
    by_contra ho
    have hr : dist (chart Ω z) w = R :=
      (mem_closedBall.mp hz).antisymm (le_of_not_gt (mt mem_ball.mpr ho))
    have hub := hC z (mem_image_of_mem _ hz)
    have hle : (↑((u x).toReal + (-q (chart Ω x))) : EReal) ≤ ↑(C + (-q (chart Ω z))) := by
      rw [EReal.coe_add C]
      exact hlo.trans (add_le_add hub le_rfl)
    have hv := EReal.coe_le_coe_iff.mp hle
    unfold q at hv
    rw [dist_eq_norm] at hr
    rw [hr] at hv
    linarith only [hv,hbar]
  have hzy : chart Ω z = w := by
    by_contra hne
    have hs : ContDiffAt ℝ 2 q (chart Ω z) :=
      contDiffAt_const.mul (radial_power β hne).1
    apply chart_power_excluded hk hkn hn hβ hβ' hε' hne
      (chart_contact ((paperPhi_iff hk hkn hΩ).mpr hu) hs hzfin ?_)
    filter_upwards [hU.mem_nhds hzU] with t ht
    exact hm (hin ht)
  have heq : z = y := (chartEmbed hΩ).injective hzy
  exact heq ▸ hzfin

/-- Theorem 1.1 above the critical range. -/
theorem maximum_large (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < 2*k) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hv : Phi k v) {ν : Measure Ω}
    (a : ν ≤ hessianMeasure k u) (b : ν ≤ hessianMeasure k v) :
    ν ≤ hessianMeasure k (u ⊔ v) := by
  have h := off_poles hk hkn hΩ hu hv a b
  have he : poles u v = ∅ :=
    eq_empty_of_forall_notMem (fun x hx => no_poles_large hk hkn hn hΩ hu x hx.1)
  simpa only [he,compl_empty,Measure.restrict_univ] using h

end Hessian.Verified
