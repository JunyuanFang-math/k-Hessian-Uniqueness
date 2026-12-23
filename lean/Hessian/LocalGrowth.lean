import Hessian.Growth

/-!
# Growth on a neighborhood of a closed ball

A smooth cutoff extends the entries of B without changing their derivatives
on the closed ball. Radial projection gives a continuous extension of e.
-/

open MeasureTheory Filter Topology Metric Set Matrix
noncomputable section
namespace Hessian.Growth
variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

private theorem larger_ball {R : ℝ} {U : Set X}
    (hU : IsOpen U) (hsub : closedBall (0 : X) R ⊆ U) :
    ∃ s : ℝ, R < s ∧ closedBall (0 : X) s ⊆ U := by
  let K := closedBall (0 : X) (R+1) ∩ Uᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right hU.isClosed_compl
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne continuous_norm.continuousOn
    have hR : R < ‖x‖ := lt_of_not_ge (fun h => hx.2 (hsub (mem_closedBall_zero_iff.mpr h)))
    obtain ⟨s, hrs, hsx⟩ := exists_between hR
    refine ⟨s, hrs, fun y hy => ?_⟩
    by_contra h
    have hle := hsx.le.trans (mem_closedBall_zero_iff.mp hx.1)
    exact hsx.not_ge ((hmin (show y ∈ K from
      ⟨closedBall_subset_closedBall hle hy, h⟩)).trans (mem_closedBall_zero_iff.mp hy))
  exact ⟨R+1, by linarith, fun y hy => by_contra fun h => hne ⟨y, hy, h⟩⟩

private theorem extend_entry {R : ℝ} {U : Set X} {f : X → ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : closedBall (0 : X) R ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∃ g : X → ℝ, ContDiff ℝ 1 g ∧ ∀ x ∈ closedBall (0 : X) R, g =ᶠ[𝓝 x] f := by
  obtain ⟨s, hRs, hs⟩ := larger_ball hU hsub
  obtain ⟨t, hrt, hts⟩ := exists_between hRs
  have ht := hR.trans hrt
  have hden : 0 < s^2 - t^2 := sub_pos.mpr (by gcongr)
  let w := fun x : X => Real.smoothTransition ((s^2 - ‖x‖^2)/(s^2-t^2))
  have hw : ContDiff ℝ 1 w :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun x : X => ‖x‖ ^ 2))).div_const _)
  refine ⟨fun x => w x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ closedBall (0 : X) s
    · exact hw.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    have ho : s < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (lt_mem_nhds ho)] with y hy
    have hy' : s < ‖y‖ := hy
    have hs0 := ht.trans hts
    have hwy : w y = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by gcongr)) hden.le)
    rw [hwy, zero_mul]
  · intro x hx
    have hx' : ‖x‖ < t := (mem_closedBall_zero_iff.mp hx).trans_lt hrt
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hx')] with y hy
    have hy' : ‖y‖ < t := hy
    have hwy : w y = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hden).mpr (by rw [one_mul]; gcongr))
    rw [hwy, one_mul]

private theorem extend_error {R : ℝ} {e : X → ℝ}
    (hR : 0 < R) (he : ContinuousOn e (closedBall (0 : X) R)) :
    ∃ f : X → ℝ, Continuous f ∧ EqOn f e (closedBall (0 : X) R) := by
  let q := fun x : X => (R / max R ‖x‖) • x
  have hpos (x : X) := hR.trans_le (le_max_left R ‖x‖)
  have hc : Continuous q :=
    (continuous_const.div (continuous_const.max continuous_norm) (fun x => (hpos x).ne')).smul
      continuous_id
  have hq (x : X) : q x ∈ closedBall (0 : X) R := by
    rw [mem_closedBall_zero_iff, show q x = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR (hpos x)), div_mul_eq_mul_div, div_le_iff₀ (hpos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  refine ⟨e ∘ q, he.comp_continuous hc hq, ?_⟩
  intro x hx
  simp [q, max_eq_left (mem_closedBall_zero_iff.mp hx), hR.ne']

variable [DecidableEq ι] [Nonempty ι]

/-- The local growth estimate. Trace nonnegativity suffices on the open ball. -/
theorem matrix_growth_local_of_trace {U : Set X} {B : ι → ι → X → ℝ}
    {e : X → ℝ} {r R d : ℝ}
    (hU : IsOpen U) (hsub : closedBall (0 : X) R ⊆ U)
    (hB : ∀ i j, ContDiffOn ℝ 1 (B i j) U) (he : ContinuousOn e (closedBall (0 : X) R))
    (ht : ∀ x ∈ ball (0 : X) R, 0 ≤ trace B x)
    (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hform : ∀ x ∈ ball (0 : X) R, ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ w) ≤ trace B x / d + e x)
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in ball (0 : X) r, trace B x) ≤ (r/R) ^ d * (∫ x in ball (0 : X) R, trace B x) +
       d * ((∫ x in ball (0 : X) R, e x) + R * ∫ x in ball (0 : X) R, divNorm B x) := by
  have hR := hr.trans_le hrR
  choose A ha hloc using fun i j => extend_entry hR hU hsub (hB i j)
  obtain ⟨f, hf, hfe⟩ := extend_error hR he
  have heq (i j : ι) (x : X) (hx : x ∈ closedBall (0 : X) R) :
      A i j x = B i j x := (hloc i j x hx).self_of_nhds
  have htAB : EqOn (trace A) (trace B) (closedBall (0 : X) R) := by
    intro x hx
    exact Finset.sum_congr rfl fun i _ => heq i i x hx
  have hdiv : EqOn (divNorm A) (divNorm B) (closedBall (0 : X) R) := by
    intro x hx
    have hdAB (i j : ι) : fderiv ℝ (A i j) x = fderiv ℝ (B i j) x :=
      (hloc i j x hx).fderiv_eq
    have hcol (u : ι → X) : Divergence.columnDiv u A x = Divergence.columnDiv u B x := by
      funext l
      simp only [Divergence.columnDiv, hdAB]
    rw [divNorm, divNorm, hcol]
  have htrace : Continuous (trace A) :=
    continuous_finsetSum _ fun i _ => (ha i i).continuous
  have hclose : closure (ball (0 : X) R) = closedBall (0 : X) R := closure_ball _ hR.ne'
  have ht' : ∀ x ∈ closedBall (0 : X) R, 0 ≤ trace A x := by
    rw [← hclose]
    exact fun _ hx => le_on_closure (fun y hy => (ht y hy).trans_eq
      (htAB (ball_subset_closedBall hy)).symm) continuousOn_const htrace.continuousOn hx
  have hf0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ f x := fun x hx =>
    (he0 x hx).trans_eq (hfe hx).symm
  have hquad : ∀ x ∈ closedBall (0 : X) R, ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => A i j x) *ᵥ w) ≤ trace A x / d + f x := by
    rw [← hclose]
    intro x hx w hw
    have hmat : Continuous (fun y => Matrix.of (fun i j => A i j y)) :=
      continuous_matrix fun i j => (ha i j).continuous
    apply le_on_closure _ (continuous_const.dotProduct
      (hmat.matrix_mulVec continuous_const)).continuousOn
      ((htrace.div_const _).add hf).continuousOn hx
    intro y hy
    have hy' := ball_subset_closedBall hy
    simp only [Pi.add_apply, heq _ _ y hy', htAB hy', hfe hy']
    exact hform y hy w hw
  have hmain := matrix_growth ha hf ht' hf0 hquad hd hr hrR
  rw [setIntegral_congr_fun measurableSet_closedBall
        (htAB.mono (closedBall_subset_closedBall hrR)),
      setIntegral_congr_fun measurableSet_closedBall htAB,
      setIntegral_congr_fun measurableSet_closedBall hfe,
      setIntegral_congr_fun measurableSet_closedBall hdiv] at hmain
  simpa only [Cut.ball_eq_closed] using hmain

/-- Revised Lemma 3.2 with a C¹ matrix field on an open neighborhood
of the closed ball, a continuous error there, and the matrix bound on
the open ball. The exponent d may be any strictly positive real. -/
theorem matrix_growth_local {U : Set X} {B : ι → ι → X → ℝ}
    {e : X → ℝ} {r R d : ℝ}
    (hU : IsOpen U) (hsub : closedBall (0 : X) R ⊆ U)
    (hB : ∀ i j, ContDiffOn ℝ 1 (B i j) U) (he : ContinuousOn e (closedBall (0 : X) R))
    (hpos : ∀ x ∈ ball (0 : X) R, (Matrix.of (fun i j => B i j x)).PosSemidef)
    (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hform : ∀ x ∈ ball (0 : X) R, ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ w) ≤ trace B x / d + e x)
    (hd : 0 < d) (hr : 0 < r) (hrR : r < R) :
    (∫ x in ball (0 : X) r, trace B x) ≤ (r/R) ^ d * (∫ x in ball (0 : X) R, trace B x) +
       d * (∫ x in ball (0 : X) R, e x) + d * R * (∫ x in ball (0 : X) R, divNorm B x) := by
  have ht : ∀ x ∈ ball (0 : X) R, 0 ≤ trace B x := fun x hx => (hpos x hx).trace_nonneg
  apply (matrix_growth_local_of_trace hU hsub hB he ht he0 hform hd hr hrR.le).trans
  exact le_of_eq (by ring)

end Hessian.Growth
