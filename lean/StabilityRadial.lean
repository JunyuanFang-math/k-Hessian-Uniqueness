import Hessian.EstUpper
import Hessian.TW2Energy

/-! A linear estimate for the stability argument. We differentiate an
average integrated over a compact set and move the Laplacian to the
first variable by Fubini. No sign of the Laplacian is required. -/
open MeasureTheory Set Filter Topology Metric
open Hessian.Growth
noncomputable section

namespace TW2.Stability
variable {n : ℕ} {u : FieldFn n} {E : Set (Space n)} {r M : ℝ}
local notation "X" => Space n
local notation "D" => closedBall (0 : Space n) 1

/-- The integration by parts identity of EstUpper, before using the sign
of the Laplacian. -/
private theorem parts (hu : ContDiff ℝ 2 u) (hr : 0 < r) (hr1 : r ≤ 1)
    (x : X) (t : ℝ) :
    (∫ z in D, transition.q r z * fderiv ℝ u (x + t • z) z) =
      ∫ z in D, transition.w r z * (t * F 1 u (x + t • z)) := by
  let v := fun (i : Fin n) (z : Space n) => dir (basisVec i) u (x + t • z)
  have hd (i : Fin n) : ContDiff ℝ 1 (dir (basisVec i) u) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hv (i : Fin n) : ContDiff ℝ 1 (v i) :=
    (hd i).comp (contDiff_const.add (contDiff_id.const_smul t))
  have hz (z : Space n) : Cut.radial v z = fderiv ℝ u (x + t • z) z := by
    have he : ∑ i : Fin n, z i • basisVec i = z := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec]
        using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    have hs := congrArg (fderiv ℝ u (x + t • z)) he
    simp only [map_sum, map_smul, smul_eq_mul] at hs
    exact (Finset.sum_congr rfl fun i _ => mul_comm (v i z) (z i)).trans hs
  have hdiv (z : Space n) : Cut.divergence v z = t * F 1 u (x + t • z) := by
    have ht' : HasFDerivAt (fun y : Space n => x + t • y)
        (t • ContinuousLinearMap.id ℝ (Space n)) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).fun_const_smul t).const_add x
    simp only [Cut.divergence, F, minors, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc := (((hd i).differentiable one_ne_zero _).hasFDerivAt.comp z ht').fderiv
    change fderiv ℝ (dir (basisVec i) u ∘ (fun y : Space n => x + t • y)) z (basisVec i) = _
    rw [hc, ← dir_dir isOpen_univ hu.contDiffOn (mem_univ _) i i]
    simp [dir]
  simp_rw [← hz]
  rw [← transition.parts hv hr hr1]
  simp_rw [hdiv]

private theorem mean_upper (hu : ContDiff ℝ 2 u) (hi : Integrable u)
    (r : ℝ) (x : Space n) {δ : ℝ} (hδ : 0 < δ) {B : ℝ}
    (hb : ∀ z ∈ closedBall (0 : Space n) 1, ‖transition.q r z‖ ≤ B) :
    meanAt r u x δ ≤ B * ((δ^n)⁻¹ * ∫ y, |u y|) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ (mem_closedBall_self zero_le_one))
  have hq : Continuous (fun z : Space n => transition.q r z * u (x + δ • z)) :=
    (transition.cq r).mul (hu.continuous.comp (by fun_prop))
  have hint : Integrable (fun z => |u (x + δ • z)|) :=
    (hi.abs.comp_add_left x).comp_smul hδ.ne'
  calc
    _ ≤ ∫ z in closedBall (0 : Space n) 1, B * |u (x + δ • z)| := by
      apply setIntegral_mono_on (hq.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (hint.const_mul B).integrableOn measurableSet_closedBall
      intro z hz
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb z hz) (abs_nonneg _))
    _ ≤ ∫ z, B * |u (x + δ • z)| :=
      setIntegral_le_integral (hint.const_mul B)
        (Eventually.of_forall fun _ => mul_nonneg hB (abs_nonneg _))
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (fun z => |u (x + z)|) δ (hR := hδ.le), smul_eq_mul,
        integral_add_left_eq_self (fun z => |u z|) x,
        show Module.finrank ℝ (Space n) = n by simp [Space]]

private def avg (r : ℝ) (u : FieldFn n) (E : Set X) (t : ℝ) :=
  ∫ x in E, meanAt r u x t

private def diff (r : ℝ) (u : FieldFn n) (t : ℝ) (x z : X) :=
  transition.w r z * (t * F 1 u (x + t • z))

private lemma iter_deriv {Y : Type} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {K L : Set Y} (hK : IsCompact K) (hL : IsCompact L)
    {A B : ℝ → Y × Y → ℝ} (hA : ∀ t, Continuous (A t))
    (hB : Continuous (Function.uncurry B))
    (hd : ∀ p s, HasDerivAt (fun t => A t p) (B s p) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in K, ∫ z in L, A s (x,z) ∂μ ∂μ)
      (∫ x in K, ∫ z in L, B t (x,z) ∂μ ∂μ) t := by
  have h := hK.prod hL
  have hprod (f : Y × Y → ℝ) (hf : Continuous f) :
      (∫ p in K ×ˢ L, f p ∂μ.prod μ) = ∫ x in K, ∫ z in L, f (x,z) ∂μ ∂μ := by
    rw [← Measure.prod_restrict]
    apply integral_prod
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact h
  have hBt : Continuous (B t) := hB.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod h).exists_bound_of_continuousOn hB.continuousOn
  have he : (fun s => ∫ p in K ×ˢ L, A s p ∂μ.prod μ) =
      (fun s => ∫ x in K, ∫ z in L, A s (x,z) ∂μ ∂μ) := funext fun s => hprod _ (hA s)
  rw [← he, ← hprod _ hBt]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := B) (bound := fun _ => C)
    (μ := (μ.prod μ).restrict (K ×ˢ L)) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hA s).aestronglyMeasurable)
    ((hA t).continuousOn.integrableOn_compact h) hBt.aestronglyMeasurable ?_
    ((continuous_const (y := C)).continuousOn.integrableOn_compact h)
    (Eventually.of_forall fun p s _ => hd p s)).2
  filter_upwards [ae_restrict_mem h.measurableSet] with p hp
  exact fun s hs => hC (s,p) ⟨hs,hp⟩

private lemma avg_deriv (hu : ContDiff ℝ 2 u) (hr : 0 < r) (hr1 : r ≤ 1)
    (hE : IsCompact E) (t : ℝ) :
    HasDerivAt (avg r u E)
      (∫ x in E, ∫ z in D, diff r u t x z) t := by
  let A (s : ℝ) (p : X × X) := transition.q r p.2 * u (p.1 + s • p.2)
  let B (s : ℝ) (p : X × X) := transition.q r p.2 * fderiv ℝ u (p.1 + s • p.2) p.2
  have hd := hu.continuous_fderiv (by norm_num)
  have hA (s) : Continuous (A s) :=
    ((transition.cq r).comp continuous_snd).mul
      (hu.continuous.comp (continuous_fst.add ((continuous_const (y := s)).smul continuous_snd)))
  have hB : Continuous (Function.uncurry B) :=
    ((transition.cq r).comp (continuous_snd.comp continuous_snd)).mul
      ((hd.comp ((continuous_fst.comp continuous_snd).add
        (continuous_fst.smul (continuous_snd.comp continuous_snd)))).clm_apply
          (continuous_snd.comp continuous_snd))
  have hD (p) (s : ℝ) : HasDerivAt (fun t => A t p) (B s p) s := by
    have hx : HasDerivAt (fun a : ℝ => p.1 + a • p.2) p.2 s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const p.2).const_add p.1
    exact (((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hx).const_mul
      (transition.q r p.2))
  have hdif (x : X) : (∫ z in D, B t (x,z)) = (∫ z in D, diff r u t x z) :=
    parts hu hr hr1 x t
  have h := iter_deriv volume hE (isCompact_closedBall (0 : X) 1) hA hB hD t
  simp_rw [hdif] at h
  exact h

private lemma slope_lower (hu : ContDiff ℝ 2 u) (hi : Integrable (F 1 u))
    (hm : (∫ x, |F 1 u x|) ≤ M) (hE : IsCompact E) (r : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    -(volume.real D * M) ≤ ∫ x in E, ∫ z in D, diff r u t x z := by
  have hΔ : Continuous (F 1 u) :=
    continuousOn_univ.mp (continuous_F isOpen_univ hu.contDiffOn 1)
  have hc : Continuous (Function.uncurry (diff r u t)) :=
    ((transition.cw r).comp continuous_snd).mul
      (continuous_const.mul (hΔ.comp (continuous_fst.add
        ((continuous_const (y := t)).smul continuous_snd))))
  have hint : Integrable (Function.uncurry (diff r u t))
      ((volume.restrict E).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hE.prod (isCompact_closedBall _ _))
  rw [integral_integral_swap hint,← mul_neg,← smul_eq_mul,← setIntegral_const]
  refine integral_mono ((continuous_const (y := -M)).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)) hint.integral_prod_right ?_
  intro z
  change -M ≤ ∫ x in E, diff r u t x z
  unfold diff
  rw [integral_const_mul,integral_const_mul,← mul_assoc]
  have hf : |∫ x in E, F 1 u (x + t • z)| ≤ M := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_le_integral (hi.abs.comp_add_right (t • z))
      (Eventually.of_forall fun _ => abs_nonneg _)).trans ?_
    rwa [integral_add_right_eq_self (fun y => |F 1 u y|)]
  have hw : 0 ≤ transition.w r z := transition.nonneg _
  have hw' : transition.w r z ≤ 1 := transition.upper _
  apply (neg_le_of_abs_le ?_)
  rw [abs_mul,abs_of_nonneg (mul_nonneg hw ht)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right hw ht1).trans hw')).trans hf


private lemma avg_error (hu : ContDiff ℝ 2 u) (hi : Integrable (F 1 u))
    (hm : (∫ x, |F 1 u x|) ≤ M) (hE : IsCompact E) (hr : 0 < r) (hr1 : r ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ z in D, transition.q r z) * (∫ x in E, u x) ≤
      avg r u E δ + δ * (volume.real D * M) := by
  let A := volume.real D * M
  let J := fun t => avg r u E t + t * A
  have dJ (t) : HasDerivAt J ((∫ x in E, ∫ z in D, diff r u t x z) + 1*A) t :=
    (avg_deriv hu hr hr1 hE t).add ((hasDerivAt_id' t).mul_const A)
  have hJ : MonotoneOn J (Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (dJ t).continuousAt.continuousWithinAt
    · exact fun t _ => (dJ t).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : t ∈ Icc 0 δ := interior_subset ht
      rw [(dJ t).deriv,one_mul]
      exact neg_le_iff_add_nonneg.mp (slope_lower hu hi hm hE r h.1 (h.2.trans hδ1))
  have h0 : J 0 = (∫ z in D, transition.q r z) * (∫ x in E, u x) := by
    simp only [J,avg,meanAt,zero_smul,add_zero,integral_mul_const,integral_const_mul,zero_mul]
  rw [← h0]
  exact hJ (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le) hδ.le

private lemma avg_upper (hu : ContDiff ℝ 2 u) (hi : Integrable u)
    (r : ℝ) (hE : IsCompact E) {δ : ℝ} (hδ : 0 < δ) {B L : ℝ}
    (hb : ∀ z ∈ D, ‖transition.q r z‖ ≤ L) (hB : (∫ x, |u x|) ≤ B) :
    avg r u E δ ≤ volume.real E * (L * ((δ^n)⁻¹ * B)) := by
  have hc : Continuous (fun p : X × X => transition.q r p.2 * u (p.1 + δ • p.2)) :=
    ((transition.cq r).comp continuous_snd).mul
      (hu.continuous.comp (continuous_fst.add ((continuous_const (y := δ)).smul continuous_snd)))
  have h := hc.continuousOn.integrableOn_compact (μ := volume.prod volume)
    (hE.prod (isCompact_closedBall 0 1))
  rw [IntegrableOn,← Measure.prod_restrict] at h
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb _ (mem_closedBall_self zero_le_one))
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_mono h.integral_prod_left (continuous_const.continuousOn.integrableOn_compact hE)
    (fun x => (mean_upper hu hi r x hδ hb).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hL))

end TW2.Stability

namespace Hessian.Verified
open TW2.Stability

/-- Uniform absolute continuity from bounded L¹ norms of the function
and its Laplacian. Apply to the negative of a nonpositive function. -/
theorem radial_bound {n : ℕ} (M B ε : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : TW2.Space n → ℝ, ContDiff ℝ 2 g → Integrable g →
      Integrable (TW2.F 1 g) → (∫ x, |g x|) ≤ B → (∫ x, |TW2.F 1 g x|) ≤ M →
      ∀ E : Set (TW2.Space n), IsCompact E → (∫ x in E, g x) ≤ ε + C * volume.real E := by
  let D := closedBall (0 : TW2.Space n) 1
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight n
  let m := ∫ z in D, TW2.transition.q r z
  have hm' : 0 < m := hm
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : TW2.Space n) 1).exists_bound_of_continuousOn
    (TW2.transition.cq r).continuousOn
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL _ (mem_closedBall_self zero_le_one))
  obtain ⟨a,ha,ha'⟩ := exists_pos_mul_lt (mul_pos hm' he) (volume.real D * M)
  let δ := min a 1
  have hδ : 0 < δ := lt_min ha one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsmall : δ * (volume.real D * M) ≤ m * ε := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (min_le_left a 1) (by positivity)).trans ha'.le
  let T := L * ((δ^n)⁻¹ * B)
  refine ⟨T / m, by unfold T; positivity, ?_⟩
  intro g hg hi hd hb hΔ E hE
  have h := avg_error hg hd hΔ hE hr hr1 hδ hδ1
  have hu := avg_upper hg hi r hE hδ hL hb
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ T hm'.ne', mul_comm T, add_comm]
  exact h.trans (add_le_add hu hsmall)

end Hessian.Verified
