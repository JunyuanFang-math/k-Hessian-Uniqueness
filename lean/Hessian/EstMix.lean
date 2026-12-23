import Hessian.EstPair

/-! Algebra of the smooth cone on an open patch. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

lemma hess_add (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x} (hx : x ∈ U) : hess (u+v) x = hess u x + hess v x := by
  have hd {f : FieldFn n} (h : ContDiffOn ℝ 2 f U) {y} (hy : y ∈ U) :=
    (h.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have he : fderiv ℝ (u+v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_add (hd hu hy) (hd hv hy)
  have hd₂ {f : FieldFn n} (h : ContDiffOn ℝ 2 f U) := ((h.fderiv_of_isOpen (m := 1) hU le_rfl).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  ext i l
  simp only [hess, Matrix.of_apply, Matrix.add_apply, he.fderiv_eq,
    fderiv_add (hd₂ hu) (hd₂ hv), add_apply]

lemma hess_smul (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x} (hx : x ∈ U) (a : ℝ) :
    hess (a • u) x = a • hess u x := by
  have he : fderiv ℝ (a • u) =ᶠ[𝓝 x] a • fderiv ℝ u := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_const_smul ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) a
  have hd := ((hu.fderiv_of_isOpen (m := 1) hU le_rfl).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  ext i l
  simp only [hess, Matrix.of_apply, Matrix.smul_apply, he.fderiv_eq,
    fderiv_const_smul hd a, smul_apply]

lemma hess_sub (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x} (hx : x ∈ U) : hess (u-v) x = hess u x - hess v x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, hess_add hU hu (show ContDiffOn ℝ 2 ((-1:ℝ) • v) U from contDiffOn_const.smul hv) hx,
    hess_smul hU hv hx, neg_one_smul, sub_eq_add_neg]


lemma SmoothK.add (hu : SmoothK k U u) (hv : SmoothK k U v) (hU : IsOpen U) (hkn : k ≤ n) :
    SmoothK k U (u+v) := by
  refine ⟨hu.1.add hv.1, fun x hx => ?_⟩
  rw [hess_add hU hu.1 hv.1 hx, Hessian.TW2Bridge.cone_iff]
  exact Hessian.Chain.Admissible.add ((Hessian.TW2Bridge.cone_iff _ _).mp (hu.2 x hx))
    ((Hessian.TW2Bridge.cone_iff _ _).mp (hv.2 x hx)) (Hessian.ConeAddition.mixed hkn)

lemma SmoothK.smul (hu : SmoothK k U u) (hU : IsOpen U) {c : ℝ} (hc : 0 ≤ c) :
    SmoothK k U (c • u) := by
  refine ⟨contDiffOn_const.smul hu.1, fun x hx => ?_⟩
  rw [hess_smul hU hu.1 hx, Hessian.TW2Bridge.cone_iff]
  exact Hessian.Chain.Admissible.smul ((Hessian.TW2Bridge.cone_iff _ _).mp (hu.2 x hx)) hc

lemma F_le_add (hkn : k ≤ n) (hj : j ≤ k) (hU : IsOpen U)
    (hu : SmoothK k U u) (hv : SmoothK k U v) {x} (hx : x ∈ U) :
    F j u x ≤ F j (u+v) x := by
  by_cases h : j = 0
  · subst j; exact le_rfl
  apply le_trans (le_add_of_nonneg_right (F_nonneg_smooth hv hx hj))
  simp only [F, hess_add hU hu.1 hv.1 hx, Hessian.TW2Bridge.minors_eq_sigma]
  exact Hessian.ConeAddition.mixed hkn _ _
    ((Hessian.TW2Bridge.cone_iff _ _).mp (hu.2 x hx))
    ((Hessian.TW2Bridge.cone_iff _ _).mp (hv.2 x hx)) j (by omega) hj

end TW2
