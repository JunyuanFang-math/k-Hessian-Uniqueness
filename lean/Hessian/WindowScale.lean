import Hessian.Window
import Hessian.SpaceScale

/-! The scaling law on expanding balls in Section 4. The two errors
in the definition of the graph acquire different positive factors.
The accuracy of the original approximation is chosen for both. -/
open MeasureTheory Metric Set
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean Zoom Tangent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
private theorem affine_indicator (x : Y) {s : ℝ} (hs : 0 < s) (R : ℝ) (f : Y → ℝ) :
    (ball (0 : Y) R).indicator (fun y => f (x + s • y)) =
      fun y => (ball x (s*R)).indicator f (x + s • y) := by
  funext y
  have he : x + s • y ∈ ball x (s*R) ↔ y ∈ ball 0 R := by
    rw [← zoom_open_ball x hs,mem_preimage,zoom,add_sub_cancel_left,inv_smul_smul₀ hs.ne']
  by_cases hy : y ∈ ball 0 R
  · rw [indicator_of_mem hy,indicator_of_mem (he.mpr hy)]
  · rw [indicator_of_notMem hy,indicator_of_notMem (mt he.mp hy)]

omit [DecidableEq ι] in
private theorem affine_integral (x : Y) {s : ℝ} (hs : 0 < s) (f : Y → ℝ) :
    (∫ y, f (x + s • y)) = (s^N)⁻¹ * ∫ y, f y := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (x + z)) s (hR := hs.le),
    integral_add_left_eq_self,smul_eq_mul,finrank_euclideanSpace]

omit [DecidableEq ι] in
private theorem scale_L1 (x : Y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (R d : ℝ) (p f : Y → ℝ) :
    (∫ y in ball 0 R, |change x s t d p y - change x s t d f y|) =
    ((s^N)⁻¹/t) * ∫ y in ball x (s*R), |p y - f y| := by
  simp only [change,add_sub_add_right_eq_sub,← sub_div,abs_div,abs_of_pos ht]
  rw [integral_div, ← integral_indicator measurableSet_ball,
    affine_indicator x hs R (fun y => |p y - f y|),
    affine_integral x hs ((ball x (s*R)).indicator (fun y => |p y - f y|)),
    integral_indicator measurableSet_ball]
  ring

omit [DecidableEq ι] in
private theorem scale_integrable (x : Y) {s t R : ℝ} (hs : 0 < s)
    (d : ℝ) {p : Y → ℝ} (hi : IntegrableOn p (ball x (s*R)) volume) :
    IntegrableOn (change x s t d p) (ball 0 R) volume := by
  have hj : IntegrableOn (fun y => p (x + s • y)) (ball 0 R) volume := by
    rw [← integrable_indicator_iff measurableSet_ball,affine_indicator x hs]
    exact ((hi.integrable_indicator measurableSet_ball).comp_add_left x).comp_smul hs.ne'
  exact (hj.integrable.div_const t).add (integrableOn_const measure_ball_lt_top.ne (C := d))

theorem window_scale {x : Y} {s t R : ℝ} (hs : 0 < s) (ht : 0 < t) (d : ℝ)
    {p : Y → ℝ} (hw : window k x (s*R) p) :
    window k 0 R (change x s t d p) := by
  intro y hy
  obtain ⟨hp,ha⟩ := hw _ (affine_ball x hs R hy)
  have h : ContDiffAt ℝ 2 (fun z : Y => x + s • z) y :=
    contDiffAt_const.add (contDiffAt_id.const_smul s)
  exact ⟨((hp.comp y h).div_const t).add contDiffAt_const,change_cone hs ht d ha⟩

theorem scaled_test (hn : 2*k ≤ N) (x : Y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (d : ℝ) (p ψ : Y → ℝ) :
    (∫ y, ψ y * op k (change x s t d p) y) =
      factor Y k s t * ∫ y, (ψ ∘ zoom x s) y * op k p y := by
  let g := fun y => (ψ ∘ zoom x s) y * op k p y
  have he (y : Y) :
      ψ y * op k (change x s t d p) y = (s^2/t)^k * g (x + s • y) := by
    simp only [g,Function.comp_apply,zoom,add_sub_cancel_left,inv_smul_smul₀ hs.ne',change_op]
    ring
  simp_rw [he]
  rw [integral_const_mul,affine_integral x hs g,← zoom_jacobian hn hs ht, factor,
    finrank_euclideanSpace]
  change _ = _ * ∫ y, g y
  field_simp

/-- A single test after rescaling reduces to the pullback test supported
on the corresponding smaller ball in the original coordinates. -/
theorem onBall_scale (hn : 2*k ≤ N) {x : Y} {r : ℝ} {f : Y → ℝ} {μ : Measure Y}
    (h : onBall k x r f μ) {s t R : ℝ} (hs : 0 < s) (ht : 0 < t)
    (_hR : 0 < R) (hr : s*R < r) (d : ℝ) :
    onBall k 0 R (change x s t d f) (rescale x s (factor Y k s t) μ) := by
  intro a ha haR ψ hψ _ hsup ε hε
  have hsa : 0 < s*a := mul_pos hs ha
  have har : s*a < r := (mul_lt_mul_of_pos_left haR hs).trans hr
  have hsub : tsupport (ψ ∘ zoom x s) ⊆ ball x (s*a) := by
    rw [← zoom_open_ball x hs]
    exact (tsupport_comp_subset_preimage _ (zoom_continuous x s)).trans (preimage_mono hsup)
  have hcomp : HasCompactSupport (ψ ∘ zoom x s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans (hsub.trans ball_subset_closedBall))
  let A := (s^N)⁻¹ / t
  let B := factor Y k s t
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B factor; positivity
  let δ := min (ε / A) (ε / B)
  have hδ : 0 < δ := lt_min (div_pos hε hA) (div_pos hε hB)
  obtain ⟨p,hw,hi,hl,he⟩ := h _ hsa har _ (hψ.comp (zoom_continuous x s)) hcomp hsub δ hδ
  refine ⟨change x s t d p,window_scale hs ht d hw,scale_integrable x hs d hi,?_,?_⟩
  · rw [scale_L1 x hs ht]
    exact (lt_div_iff₀' hA).mp (hl.trans_le (min_le_left _ _))
  · rw [scaled_test hn x hs ht, rescale_integral _ _ hB.le hψ, ← mul_sub, abs_mul,
      abs_of_pos hB]
    exact (lt_div_iff₀' hB).mp (he.trans_le (min_le_right _ _))

end Hessian.Reg
