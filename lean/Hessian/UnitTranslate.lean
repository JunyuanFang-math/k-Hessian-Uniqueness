import Hessian.UnitPaste

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

open scoped NNReal

theorem translate_test {w : Y → ℝ} (hw : Sub k w) (a x : Y) (c : ℝ) (hx : x ∈ ball a 1) :
    TestAt k (fun z => w (z-a)-c) x := by
  intro ψ hp hm
  have hi : x-a ∈ ball (0 : Y) 1 := by simpa [mem_ball,dist_eq_norm] using hx
  let p := fun z => ψ (a+z)
  have he : a+(x-a) = x := by abel
  have hh : ContDiffAt ℝ 2 p (x-a) :=
    ContDiffAt.comp (x-a) (show ContDiffAt ℝ 2 ψ (a+(x-a)) by rwa [he]) (by fun_prop)
  have hl : IsLocalMax (w - p) (x-a) := by
    have ht : Tendsto (fun z => a+z) (𝓝 (x-a)) (𝓝 x) := by
      simpa only [Pi.add_apply,he] using! ((continuous_const.add continuous_id' :
        Continuous (fun z : Y => a+z)).continuousAt (x := x-a)).tendsto
    change ∀ᶠ z in 𝓝 x, w (z-a) - c - ψ z ≤ w (x-a) - c - ψ x at hm
    change ∀ᶠ z in 𝓝 (x-a), w z - ψ (a+z) ≤ w (x-a) - ψ (a+(x-a))
    filter_upwards [ht.eventually hm] with z hz
    rw [he]
    rw [add_sub_cancel_left] at hz
    linarith
  have e : D2 p (x-a) = D2 ψ x := by
    rw [show p = Zoom.change a 1 1 0 ψ by ext z; simp [Zoom.change,p]]
    simpa [he] using change_D2 a 1 1 0 ψ (x-a)
  have h := hw _ hi p hh hl
  unfold op at h ⊢
  rwa [e] at h

/-- Data used in the envelope argument. -/
structure Bounds (k : ℕ) (f l b : Y → ℝ) (C : ℝ≥0) : Prop where
  lower : Competitor k f l
  trace : ∀ x ∈ sphere (0 : Y) 1, l x = f x ∧ b x = f x
  upper : ∀ w, Competitor k f w → ∀ x ∈ closedBall (0 : Y) 1, w x ≤ b x
  lip_l : LipschitzOnWith C l (closedBall 0 1)
  lip_b : LipschitzOnWith C b (closedBall 0 1)

variable {f l b : Space ι → ℝ} {C : NNReal}

theorem Bounds.le {w : Y → ℝ} (h : Bounds k f l b C) (hw : Competitor k f w)
    (x : Y) (hx : x ∈ closedBall 0 1) : w x ≤ envelope k f x := by
  have hb : BddAbove {a : ℝ | ∃ v, Competitor k f v ∧ a = v x} := by
    refine ⟨b x,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact h.upper v hv x hx
  exact le_csSup hb ⟨w,hw,rfl⟩

theorem Bounds.least (h : Bounds k f l b C) (x : Y) (a : ℝ)
    (ha : ∀ w, Competitor k f w → w x ≤ a) : envelope k f x ≤ a := by
  refine csSup_le ⟨l x,l,h.lower,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact ha v hv

theorem Bounds.trace_eq (h : Bounds k f l b C) (x : Y) (hx : x ∈ sphere 0 1) :
    envelope k f x = f x :=
  le_antisymm (h.least x _ fun _ hw => hw.2.2 x hx)
    ((h.trace _ hx).1.symm.le.trans (h.le h.lower x (sphere_subset_closedBall hx)))

omit [DecidableEq ι] in
private theorem lip_shift {g : Y → ℝ} {D : ℝ≥0} (hl : LipschitzOnWith D g (closedBall 0 1))
    {a z : Y} (hz : z ∈ closedBall 0 1) (ha : z-a ∈ closedBall 0 1) :
    g (z-a) - ↑D * ‖a‖ ≤ g z := by
  have h := hl.dist_le_mul _ ha z hz
  rw [Real.dist_eq,dist_eq_norm (z-a),show z-a-z = -a by abel,norm_neg] at h
  exact sub_le_comm.mp ((le_abs_self _).trans h)

/-- Translations of competitors are lowered by the common boundary modulus,
then pasted to the lower barrier along the translated boundary. -/
theorem Bounds.shift (h : Bounds k f l b C) {w : Y → ℝ} (hw : Competitor k f w) (a : Y) :
    ∃ v, Competitor k f v ∧ ∀ x ∈ ball a 1, w (x-a) - ↑C * ‖a‖ ≤ v x := by
  have hc (z : Y) (hz : z ∈ closedBall a 1) : z-a ∈ closedBall (0 : Y) 1 := by
    simpa [mem_closedBall,dist_eq_norm] using hz
  apply paste (w := fun z => w (z-a) - ↑C * ‖a‖) one_pos h.lower
  · exact (hw.1.comp (show ContinuousOn (fun z : Y => z - a) (closedBall 0 1 ∩ closedBall a 1) by fun_prop)
      (fun z hz => hc z hz.2)).sub continuousOn_const
  · exact fun z _ hz => translate_test hw.2.1 a z _ hz
  · intro z hz hs
    have hh : z-a ∈ sphere (0 : Y) 1 := by simpa [mem_sphere,dist_eq_norm] using hs
    have ht : w (z-a) ≤ l (z-a) := (hw.2.2 _ hh).trans_eq (h.trace _ hh).1.symm
    exact (sub_le_sub ht le_rfl).trans (lip_shift h.lip_l hz (sphere_subset_closedBall hh))
  · intro z hz hs
    have ht := hc z (ball_subset_closedBall hs)
    exact ((sub_le_sub (h.upper w hw _ ht) le_rfl).trans
      (lip_shift h.lip_b (sphere_subset_closedBall hz) ht)).trans_eq (h.trace z hz).2

theorem Bounds.diff (h : Bounds k f l b C) (x : Y) (hx : x ∈ closedBall 0 1)
    (y : Y) (hy : y ∈ closedBall 0 1) :
    envelope k f x - envelope k f y ≤ ↑C * dist x y := by
  apply sub_le_iff_le_add.mpr
  apply h.least
  intro w hw
  rcases (mem_closedBall.mp hx).lt_or_eq with hi|hi
  · obtain ⟨v,hv,hg⟩ := h.shift hw (y-x)
    have he : y ∈ ball (y-x) 1 := by
      simpa [mem_ball,dist_eq_norm,sub_sub_cancel] using hi
    have hg' := (hg y he).trans (h.le hv _ hy)
    rw [sub_sub_cancel,← dist_eq_norm,dist_comm] at hg'
    linarith
  · have hs := mem_sphere.mpr hi
    have hle := h.lip_l.dist_le_mul _ hx _ hy
    rw [Real.dist_eq] at hle
    have ht := (hw.2.2 _ hs).trans_eq (h.trace _ hs).1.symm
    linarith [le_abs_self (l x - l y),h.le h.lower y hy]

theorem Bounds.lipschitz (h : Bounds k f l b C) :
    LipschitzOnWith C (envelope k f) (closedBall 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  have ht := h.diff y hy x hx
  rw [dist_comm] at ht
  exact abs_sub_le_iff.mpr ⟨h.diff x hx y hy,ht⟩

end Hessian.Reg.Perron
