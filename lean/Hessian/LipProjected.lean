import Hessian.LipCurvature
import Hessian.LipMajor
import Hessian.LipRoof

/-! A lower touching function for the penalized supremum. We move the
maximizing point only in directions perpendicular to y − x. -/
open Metric Matrix Filter Topology
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
private theorem projected_distance {x y e : Y} {d : ℝ} (he : ‖e‖ = 1)
    (hd : 0 < d) (hxy : y - x = d • e) :
    ∀ᶠ z in 𝓝 x, dist (y + proj e (z-x)) z = d - ⟪e,z-x⟫_ℝ := by
  have hc : Continuous (fun z => d - ⟪e,z-x⟫_ℝ) := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt (x₀ := x)
    (by simpa using hd)] with z hz
  have hv : y + proj e (z-x) - z = (d - ⟪e,z-x⟫_ℝ) • e := by
    rw [proj_apply,sub_smul,← hxy]
    abel
  rw [dist_eq_norm,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hz,he,mul_one]

/-- At a nonzero maximizing displacement, the projected lower test is
admissible at the contact point. The constant in the quadratic remainder
is chosen from the dimension-dependent projection margin. -/
theorem projected_contact (hk : 1 ≤ k) (hkn : k ≤ N) :
    ∃ J θ : ℝ, 0 < J ∧ 0 < θ ∧
      ∀ R M : ℝ, 0 < R → 0 < M → ∀ h : Y → ℝ, ContDiff ℝ ∞ h →
      (∀ z, Chain.Admissible k (D2 h z)) → ∀ x ∈ ball (0 : Y) R,
      ∀ y ∈ ball (0 : Y) (2*R), 0 < dist y x → dist y x ≤ θ * (R * chi R x) →
      IsMaxOn (fun z => h z - cost R M J x (dist z x)) (closedBall 0 (2*R)) y →
      ∃ p : Y → ℝ, ContDiffAt ℝ 2 p x ∧ Chain.Admissible k (D2 p x) ∧
        p x = h y - cost R M J x (dist y x) ∧ ∀ᶠ z in 𝓝 x, p z ≤ roof R M J h z := by
  obtain ⟨ε,hε,hproj⟩ := projection_scaled hk hkn
  obtain ⟨J,θ,hJ,hθ,hJθ,hcost⟩ := majorant ι hε
  refine ⟨J,θ,hJ,hθ,fun R M hR hM h hh ha x hx y hy hd hs hm => ?_⟩
  let d := dist y x
  let e := d⁻¹ • (y-x)
  have he : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (y-x) from rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos (show 0 < d from hd),← dist_eq_norm]
    exact inv_mul_cancel₀ hd.ne'
  have hxy : y-x = d • e := (smul_inv_smul₀ hd.ne' (y-x)).symm
  obtain ⟨hb,hneg⟩ := negative_direction hR hM hJ hJθ hx hy hd hs he hxy
    (hh.contDiffAt.of_le (by simp)) hm
  let B := bend R M J x
  have had := hproj (D2 h y) (ha y) (coeffs e) (by rw [coeffs_norm,he,one_pow])
    (2*B) (2*(ε*B)) (by exact mul_pos (by norm_num) hb) hneg (by linarith)
  obtain ⟨l,hl⟩ := hcost R M hR hM x hx d hd hs e he
  let g (z : Y) := y + proj e (z-x)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  let p (z : Y) := h (g z) - (cost R M J x d + l (z-x) + ε * B * ‖z-x‖^2)
  have hu : ContDiff ℝ ∞ (h ∘ g) := hh.comp hg
  have hp : ContDiff ℝ ∞ p := by
    have hn : ContDiff ℝ ∞ (fun z => ‖z-x‖^2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact hu.sub ((contDiff_const.add (l.contDiff.comp
      (contDiff_id.sub contDiff_const))).add (contDiff_const.mul hn))
  refine ⟨p,hp.contDiffAt.of_le (by simp),?_,?_,?_⟩
  · have heq := affine_sub_D2 hu x (cost R M J x d) l (ε * B)
    have hess : D2 (h ∘ g) x = _ := proj_D2
      (hh.contDiffAt.of_le (by simp) : ContDiffAt ℝ 2 h y) x e
    rw [hess] at heq
    rw [show D2 p x = _ from heq]
    exact had.1
  · simp [p,g,d]
  · have hgx : g x = y := by simp [g]
    have hy' : ∀ᶠ z in 𝓝 x, g z ∈ ball 0 (2*R) :=
      hg.continuous.continuousAt.eventually (isOpen_ball.mem_nhds (by rwa [hgx]))
    filter_upwards [hy',hl,projected_distance he hd hxy] with z hz hq heq
    refine le_trans (sub_le_sub_left ?_ (h (g z)))
      (le_roof R M J hh.continuous z (g z) (ball_subset_closedBall hz))
    rw [show dist (g z) z = _ from heq]
    exact hq

end Hessian.Reg.Perron
