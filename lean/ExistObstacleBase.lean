import Hessian.UnitPerron
import Hessian.EstLocal
import ExistConeMean

/-! Obstacle envelopes on the whole coordinate space. Each competitor
has a smooth local lower support at every point. This property is stable
under maxima and under the average of two translates. -/
open Filter Topology Set Metric
noncomputable section
namespace Hessian.Verified.Obstacle
variable {n k : ℕ} {O b u v : Point n → ℝ} {x : Point n} {C : ℝ}

def UnitCone (k : ℕ) (A : Mat n) : Prop :=
  Chain.Admissible k A ∧ 1 ≤ sigma k A

def Mean (n k : ℕ) : Prop :=
  ∀ {A B : Mat n}, UnitCone k A → UnitCone k B → UnitCone k ((1/2 : ℝ) • (A+B))

theorem mean_law (hk : 1 ≤ k) (hkn : k ≤ n) : Mean n k :=
  fun {_ _} ha hb => cone_mean hk hkn ha.1 hb.1 ha.2 hb.2

def Support (k : ℕ) (u : Point n → ℝ) (x : Point n) : Prop :=
  ∃ p : Point n → ℝ, ContDiffAt ℝ 2 p x ∧ UnitCone k (hessian p x) ∧
    p x = u x ∧ ∀ᶠ y in 𝓝 x, p y ≤ u y

structure Competitor (k : ℕ) (O u : Point n → ℝ) : Prop where
  cont : Continuous u
  le : u ≤ O
  touch : ∀ x, Support k u x

theorem Support.of_touch (h : Support k u x) (he : u x = v x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ v y) :
    Support k v x := by
  obtain ⟨p,hp,ha,heq,hpt⟩ := h
  exact ⟨p,hp,ha,heq.trans he,(hpt.and hle).mono fun _ h => h.1.trans h.2⟩

theorem Competitor.sup (hu : Competitor k O u) (hv : Competitor k O v) :
    Competitor k O (u ⊔ v) := by
  refine ⟨hu.cont.sup hv.cont,sup_le hu.le hv.le,fun y => ?_⟩
  rcases le_total (u y) (v y) with h|h
  · exact (hv.touch y).of_touch (sup_eq_right.mpr h).symm
      (Eventually.of_forall fun _ => le_sup_right)
  · exact (hu.touch y).of_touch (sup_eq_left.mpr h).symm
      (Eventually.of_forall fun _ => le_sup_left)

theorem hess_tr (u : Point n → ℝ) (x h : Point n) :
    hessian (fun y => u (y+h)) x = hessian u (x+h) := by
  have he : fderiv ℝ (fun y => u (y+h)) = fun y => fderiv ℝ u (y+h) :=
    funext fun _ => fderiv_comp_add_right _
  unfold hessian
  rw [he,fderiv_comp_add_right]

theorem hess_const (u : Point n → ℝ) (x : Point n) (c : ℝ) :
    hessian (fun y => u y + c) x = hessian u x := by
  have he : fderiv ℝ (fun y => u y + c) = fderiv ℝ u := funext fun _ => fderiv_add_const _
  unfold hessian
  rw [he]

theorem hess_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hessian (u+v) x = hessian u x + hessian v x := by
  have hd : fderiv ℝ (u+v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with y hy hz
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold hessian
  rw [hd.fderiv_eq, fderiv_add
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem Support.translate (h : Point n) (hp : Support k u (x+h)) :
    Support k (fun y => u (y+h)) x := by
  obtain ⟨p,hs,ha,he,hle⟩ := hp
  refine ⟨fun y => p (y+h),hs.comp (f := fun y => y+h) x
    (contDiffAt_id.add contDiffAt_const),?_,he,?_⟩
  · rw [hess_tr]
    exact ha
  · exact ((continuous_id.add (continuous_const (y := h))).continuousAt (x := x)).eventually hle

theorem Support.mean (hm : Mean n k) (hu : Support k u x) (hv : Support k v x) (d : ℝ) :
    Support k (fun z => (u z + v z) / 2 + d) x := by
  obtain ⟨p,hp,ha,he,hpt⟩ := hu
  obtain ⟨q,hq,hb,hf,hqt⟩ := hv
  let w := (1/2 : ℝ) • (p+q)
  have hw : ContDiffAt ℝ 2 w x := contDiffAt_const.smul (hp.add hq)
  have heq (z) : w z = (p z + q z) / 2 := by simp [w]; ring
  refine ⟨fun z => w z + d,hw.add contDiffAt_const,?_,?_,?_⟩
  · rw [hess_const,Homogeneity.d2,hess_add hp hq]
    exact hm ha hb
  · simp only [heq,he,hf]
  · filter_upwards [hpt,hqt] with y hy hz
    rw [heq]
    linarith

theorem Competitor.shift_mean (hm : Mean n k)
    (hsemi : ∀ x h, O (x+h)+O (x-h)-2*O x ≤ C*‖h‖^2)
    (hu : Competitor k O u) (hv : Competitor k O v) (h : Point n) :
    Competitor k O (fun y => (u (y+h) + v (y+ -h)) / 2 + -(C*‖h‖^2/2)) := by
  refine ⟨?_,fun x => ?_,fun x =>
    Support.mean hm (Support.translate h (hu.touch (x+h)))
      (Support.translate (-h) (hv.touch (x+ -h))) _⟩
  · exact (((hu.cont.comp (continuous_id.add continuous_const)).add
      (hv.cont.comp (continuous_id.add continuous_const))).div_const _).add continuous_const
  · have he := hsemi x h
    rw [sub_eq_add_neg x h] at he
    linarith [hu.le (x+h),hv.le (x+ -h)]

def values (k : ℕ) (O : Point n → ℝ) (x : Point n) : Set ℝ :=
  {s | ∃ v, Competitor k O v ∧ s = v x}

def roof (k : ℕ) (O : Point n → ℝ) (x : Point n) := sSup (values k O x)

theorem bounded (k : ℕ) (O : Point n → ℝ) (x : Point n) :
    BddAbove (values k O x) := by
  refine ⟨O x,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hv.le x

theorem Competitor.below (hu : Competitor k O u) : u ≤ roof k O :=
  fun x => le_csSup (bounded k O x) ⟨u,hu,rfl⟩

variable (hb : Competitor k O b)
include hb

theorem roof_le : roof k O ≤ O := by
  intro x
  refine csSup_le (show (values k O x).Nonempty from ⟨b x,b,hb,rfl⟩) ?_
  rintro _ ⟨v,hv,rfl⟩
  exact hv.le x

theorem near (x : Point n) (s : ℝ) (hs : s < roof k O x) :
    ∃ u, Competitor k O u ∧ s < u x := by
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := (lt_csSup_iff (bounded k O x)
    (show (values k O x).Nonempty from ⟨b x,b,hb,rfl⟩)).mp hs
  exact ⟨u,hu,he⟩

theorem semiconcave (hm : Mean n k) (hsemi : ∀ x h, O (x+h)+O (x-h)-2*O x ≤ C*‖h‖^2)
    (x h : Point n) : roof k O (x+h)+roof k O (x-h)-2*roof k O x ≤ C*‖h‖^2 := by
  by_contra! hgt
  let d := (roof k O (x+h)+roof k O (x-h)-2*roof k O x-C*‖h‖^2)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨u,hu,hu'⟩ := near hb (x+h) _ (sub_lt_self _ hd)
  obtain ⟨v,hv,hv'⟩ := near hb (x-h) _ (sub_lt_self _ hd)
  have hle := (Competitor.shift_mean hm hsemi hu hv h).below x
  rw [← sub_eq_add_neg x h] at hle
  unfold d at hu' hv'
  linarith

theorem roof_continuous (hm : Mean n k)
    (hsemi : ∀ x h, O (x+h)+O (x-h)-2*O x ≤ C*‖h‖^2) : Continuous (roof k O) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,h⟩ := near hb x a ha
    exact (hu.cont.continuousAt.eventually (lt_mem_nhds h)).mono fun z hz =>
      lt_of_lt_of_le hz (hu.below z)
  · intro a ha
    obtain ⟨u,hu,h⟩ := near hb x (2*roof k O x-a) (by linarith)
    have hc : Continuous (fun z => 2*roof k O x + C*‖z-x‖^2 - u (x-(z-x))) := by
      have := hu.cont
      fun_prop
    have hl : 2*roof k O x + C*‖x-x‖^2 - u (x-(x-x)) < a := by
      simp
      linarith
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    have hs := semiconcave hb hm hsemi x (z-x)
    rw [add_sub_cancel] at hs
    linarith [hu.below (x-(z-x))]

end Hessian.Verified.Obstacle
