import Hessian.GradientBalance
import Hessian.GradientLinear
import Hessian.GradientMatrix
import Hessian.GradientSelect
import Hessian.GradientTransfer

/-! A Bernstein argument for the interior gradient estimate. At the
maximum we freeze the direction of the differential and use positivity
of the Newton tensor in that direction. -/
open TW2 Set Metric Matrix Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Gradient
variable {n k : ℕ} {x a : Space n} {U : Set (Space n)} {f : FieldFn n} {r M c : ℝ}

theorem shifted_estimate (hk : 2 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (had : ∀ y ∈ U, Cone k (hess f y))
    (hc : 0 < c) (heq : ∀ y ∈ U, TW2.F k f y = c)
    (hr : 0 < r) (hp : 0 < M) (hsub : closedBall a r ⊆ U)
    (hM : ∀ y ∈ closedBall a r, M ≤ f y ∧ f y ≤ 3*M) :
    ‖fderiv ℝ f a‖ ≤ (15*(n:ℝ)^3+18)*M/r := by
  apply center_bound ho hf hr hp hsub hM
  intro x v s hx hs hv he hm
  have hx' := ball_subset_closedBall hx
  have hu := hsub hx'
  let A := hess f x
  let b := s*(2*r/M)
  let g := cut a r
  let d := dir v f
  have hb : b*M = 2*r*s := by unfold b; field_simp
  have hb' : 0 < b := by unfold b; positivity
  have hbu : b * f x ≤ 6*r*s := by
    linarith only [hb,mul_le_mul_of_nonneg_left (hM x hx').2 hb'.le]
  have hfu : 0 < f x := hp.trans_le (hM x hx').1
  have hax : ‖x-a‖ < r := by rw [←dist_eq_norm]; exact hx
  have ht : 0 < g x := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (x-a)]) hax)
  have ht' : g x ≤ r^2 := sub_le_self _ (sq_nonneg _)
  have hnv : ‖v‖ = s := by rw [hv, LinearIsometryEquiv.norm_map,he]
  have hdv : dir v f x = s^2 := by
    rw [dir,← InnerProductSpace.toDual_symm_apply,← hv,real_inner_self_eq_norm_sq,hnv]
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by simp)
  have hg : ContDiffOn ℝ 2 g U := (cut_cd a r).contDiffOn
  have hd : ContDiffOn ℝ 2 d U :=
    (hf.fderiv_of_isOpen ho (m := 2) (by simp)).clm_apply contDiffOn_const
  have st := stationary ho hf2 hg hd hu (b := b) hm
  have hneg : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ 0 := by
    rw [show A = hess f x from rfl,hess_grad (hf2.contDiffAt (ho.mem_nhds hu)) v]
    apply le_of_mul_le_mul_left _ ht
    have w := cut_dir_bound hx' v
    rw [hnv] at w
    have w' : 0 ≤ dir v g x + 2*b*f x := by
      change 0 ≤ dir v (cut a r) x + 2*b*f x
      linarith only [(abs_le.mp w).1,hb,mul_le_mul_of_nonneg_left (hM x hx').1 hb'.le,
        mul_pos hr hs]
    have st' := st v
    change dir v g x * dir v f x + g x * dir v (dir v f) x +
      2*b*f x*dir v f x = 0 at st'
    rw [hdv] at st'
    linarith only [st', mul_nonneg w' (sq_nonneg s)]
  have hA : Cone k A := had x hu
  have hA' := (TW2Bridge.cone_iff k A).mp hA
  have hl : minors (k-1) A * s^2 ≤ pairing (k-1) A f f x := by
    have hcoord (i : Fin n) : dir (basisVec i) f x = v.ofLp i := by
      rw [dir,← InnerProductSpace.toDual_symm_apply,← hv,basisVec,
        EuclideanSpace.inner_single_right,one_mul]
      rfl
    have hv2 : s^2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [← hnv,EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct,sq]
    rw [pairing_eq,TW2Bridge.minors_eq_sigma,hv2]
    simp_rw [hcoord]
    exact lower hk hkn hA' _ hneg
  have hm' : 0 < minors (k-1) A := by
    rw [TW2Bridge.minors_eq_sigma]
    apply strict hk hkn hA'
    rw [← TW2Bridge.minors_eq_sigma]
    exact hc.trans_eq (heq x hu).symm
  have hpos : 0 ≤ tap (k-1) A (hess f x) := tap_pos hkn (by omega) hA hA
  have hs1 (i : Fin n) : |dir (basisVec i) g x| ≤ 2*r := by
    simpa [basisVec,g] using cut_dir_bound hx' (basisVec i)
  have hs2 (i : Fin n) : g x * |dir (basisVec i) d x| ≤ 14*r*s^2 := by
    apply station_bound hr hs ht.le hfu.le hb'.le hbu (hs1 i)
      ((dir_bound f x i).trans_eq he)
    have h := st (basisVec i)
    rw [show d x = s^2 from hdv] at h
    exact h
  have htest : ContDiffOn ℝ 2 (g*d + b • (f*f)) U :=
    (hg.mul hd).add ((hf2.mul hf2).const_smul b)
  have hlin := tap_max hk hkn hA' (htest.contDiffAt (ho.mem_nhds hu)) hm
  rw [tap_test ho hf2 hg hd hu,show d x = s^2 from hdv,
    show tap (k-1) A (hess d x) = 0 from differentiate hk hkn ho hf heq hu v,
    symm_pair hA hkn hk g d] at hlin
  have hy := cross hk hkn hA d g ht.le (by positivity : 0 ≤ 14*r*s^2)
    (by positivity : 0 ≤ 2*r) hs2 hs1
  refine balance hr hs hp ht.le ht' hb hb' (by positivity) hm'
    (cut_tap hk hkn hA x a r) hy (hl.trans (le_add_of_nonneg_left (mul_nonneg hfu.le hpos))) ?_
  simpa only [mul_zero,add_zero,g] using hlin

theorem local_gradient (hk : 2 ≤ k) (hkn : k ≤ n)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (had : ∀ y ∈ U, Cone k (hess f y))
    (hc : 0 < c) (heq : ∀ y ∈ U, TW2.F k f y = c)
    (hr : 0 < r) (hsub : closedBall a r ⊆ U) (hp : 0 < M)
    (hM : ∀ y ∈ closedBall a r, |f y| ≤ M) :
    ‖fderiv ℝ f a‖ ≤ (15*(n:ℝ)^3+18)*M/r := by
  let w := fun y => f y - (-(2*M))
  have hw : ContDiffOn ℝ ∞ w U := hf.sub contDiffOn_const
  have ha : ∀ y ∈ U, Cone k (hess w y) := by
    unfold w
    rw [hess_shift]
    exact had
  have he : ∀ y ∈ U, TW2.F k w y = c := by
    unfold TW2.F w
    rw [hess_shift]
    exact heq
  have h := shifted_estimate hk hkn ho hw ha hc he hr hp hsub (by
    intro y hy
    unfold w
    constructor <;> linarith [(abs_le.mp (hM y hy)).1,(abs_le.mp (hM y hy)).2])
  simpa only [w,fderiv_sub_const] using h

open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interior estimate in Lemma 4.3 for positive constant data. -/
theorem gradient (hk : 2 ≤ k) (hkn : k ≤ Fintype.card (Unit ⊕ ι)) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ p : Conditional.Space ι → ℝ, smooth k R p →
      ∀ c : ℝ, 0 < c → (∀ y ∈ ball 0 R, op k p y = c) →
      ∀ y ∈ ball 0 (R/2), ‖fderiv ℝ p y‖ ≤ C/R * Liouville.mean volume p R := by
  apply transfer (C := 15*(Fintype.card (Unit ⊕ ι) : ℝ)^3+18)
  · linarith [show 0 ≤ (Fintype.card (Unit ⊕ ι) : ℝ)^3 by positivity]
  intro U ho p hf had c hc he a r hr hsub M hp hM
  exact local_gradient hk hkn ho hf had hc he hr hsub hp hM

end Hessian.Gradient
