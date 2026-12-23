import Hessian.LipContinuous
import Hessian.LipLocal
import Hessian.LipProjected
import Hessian.LipMass

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

open MeasureTheory Liouville

omit [DecidableEq ι] in
private theorem inside_cover {R M J : ℝ} {h : Y → ℝ} {x : Y} (hx : x ∈ ball 0 R) :
    cover R M J h x = roof R M J h x := by simp [cover,hx]

omit [DecidableEq ι] in
theorem cover_diff {R M J : ℝ} (hr : 0 < R) (hm : 0 < M) (hj : 0 < J)
    {h : Y → ℝ} (hh : Continuous h) (x : Y) (hx : x ∈ ball 0 (R/2))
    (y : Y) (hy : y ∈ ball 0 (R/2)) :
    h y - cover R M J h x ≤ (M / R / (1/2 : ℝ)^(N+2)) * ‖y-x‖ := by
  have hxr : x ∈ ball 0 R := ball_subset_ball (by linarith : R/2 ≤ R) hx
  have hyr : y ∈ closedBall 0 (2*R) :=
    ball_subset_closedBall (ball_subset_ball (by linarith : R/2 ≤ 2*R) hy)
  have hχ : 1/2 ≤ chi R x := by
    rw [mem_ball,dist_zero_right] at hx
    rw [chi,le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  have hc := (chi_bounds hr hxr).1
  have hw : 0 < weight R M x := by unfold weight; positivity
  have hb : 0 < bend R M J x := by unfold bend; positivity
  have hcost : cost R M J x (dist y x) ≤ weight R M x * dist y x :=
    max_le (half_le_self (by positivity)) (sub_le_self _ (by positivity))
  have ht := le_roof R M J hh x y hyr
  rw [inside_cover hxr,← dist_eq_norm]
  apply (sub_le_comm.mp ht).trans
  exact hcost.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (pow_le_pow_left₀ (by norm_num) hχ _)) dist_nonneg)

/-- The size of the coefficient is uniform in the radius and the approximant.
The comparison constant L can depend on the fixed outer radius. -/
theorem cover_control (hk : 2 ≤ k) (hkn : k ≤ N) :
    ∃ J K : ℝ, 0 < J ∧ 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ L : ℝ,
      ∀ M : ℝ, 0 < M → ∀ h : Y → ℝ, ContDiff ℝ ∞ h →
      (∀ z, Chain.Admissible k (D2 h z)) → mean volume h (3*R) ≤ M →
      (∫ y in ball 0 R, |cover R (K*M) J h y - h y|)^k ≤
        L * ∫ y in ball 0 R, op k h y := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨J,θ,hJ,hθ,hp⟩ := projected_contact hk' hkn
  obtain ⟨K,hK,hl⟩ := localize hk' hkn hJ hθ
  refine ⟨J,K,hJ,hK,fun R hr => ?_⟩
  obtain ⟨L,hL⟩ := touch_mass hk hkn R hr
  refine ⟨L,fun M hm h hh ha hav => ?_⟩
  have hi : IntegrableOn (op k h) (ball 0 R) volume :=
    (((op_smooth k hh).continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  let w := cover R (K*M) J h
  have hge (x : Y) (hx : x ∈ ball 0 R) : h x ≤ w x :=
    (roof_ge hr (K*M) J hh.continuous _ hx).trans_eq (inside_cover hx).symm
  have he : (∫ y in ball 0 R, |w y - h y|) = ∫ y in ball 0 R, max (w y-h y) 0 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact (abs_of_nonneg (sub_nonneg.mpr (hge x hx))).trans
      (max_eq_left (sub_nonneg.mpr (hge x hx))).symm
  change (∫ y in ball 0 R, |w y - h y|)^k ≤ _
  rw [he]
  apply hL h w ⟨hh.continuous.continuousOn,hh.contDiffOn,fun z _ => ha z⟩
    (cover_continuous hr (mul_pos hK hm) J hh) _
    (fun y hy => (cover_trace R (K*M) J h y hy).symm) hi
  intro x hx
  obtain ⟨y,hy,hymax,hey⟩ := roof_max R (K*M) J hh.continuous x 0
    (mem_closedBall_self (by positivity))
  obtain ⟨hyb,hs⟩ := hl R M hr hm h hh ha hav x hx y hy hymax
  have hw : w x = h y - cost R (K*M) J x (dist y x) := (inside_cover hx).trans hey
  rcases eq_or_ne y x with rfl|hne
  · exact ⟨h,hh.contDiffAt.of_le (by simp),ha _,by simpa [cost] using hw.symm,
      eventually_of_mem (isOpen_ball.mem_nhds hx) hge⟩
  obtain ⟨p,hpc,hpa,hpe,hpl⟩ :=
    hp R (K*M) hr (mul_pos hK hm) h hh ha x hx y hyb (dist_pos.mpr hne) hs hymax
  refine ⟨p,hpc,hpa,hpe.trans hw.symm,?_⟩
  filter_upwards [hpl,isOpen_ball.mem_nhds hx] with z hz hi'
  exact hz.trans_eq (inside_cover hi').symm

end Hessian.Reg.Perron
