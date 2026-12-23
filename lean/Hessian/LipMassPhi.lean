import Hessian.UnitContact
import Hessian.BallMass
import Hessian.EstPhi

/-! A continuous function admitting smooth admissible lower supports at
every interior point passes all smooth upper tests in the paper's chart. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem touch_phi (hk : 1 ≤ k) (hkn : k ≤ N) {R : ℝ} {w : Y → ℝ}
    (hw : ContinuousOn w (closedBall 0 R))
    (ht : ∀ x ∈ ball (0:Y) R, ∃ p : Y → ℝ, ContDiffAt ℝ 2 p x ∧
      Chain.Admissible k (D2 p x) ∧ p x = w x ∧ ∀ᶠ z in 𝓝 x, p z ≤ w z) :
    Phi k (fun x : (plane ι ⁻¹' ball 0 R) => ↑(w (plane ι x.val))) := by
  let e := plane ι
  let Ω := e ⁻¹' ball 0 R
  have ho : IsOpen Ω := isOpen_ball.preimage e.continuous
  have hc : Continuous (fun x : Ω => w (e x.val)) :=
    hw.comp_continuous (e.continuous.comp continuous_subtype_val)
      (fun x => ball_subset_closedBall x.property)
  apply (paperPhi_iff hk hkn ho).mp
  refine ⟨(continuous_coe_real_ereal.comp hc).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,fun x => ⟨x,mem_connectedComponent,EReal.coe_ne_bot _⟩,?_⟩
  intro x φ hφ he hut
  obtain ⟨p,hp,ha,hpe,hpt⟩ := ht (e x.val) x.property
  let g := φ ∘ e.symm
  have hg : ContDiffAt ℝ 2 g (e x.val) :=
    (show ContDiffAt ℝ 2 φ (e.symm (e x.val)) by simpa using hφ).comp _ e.symm.contDiff.contDiffAt
  have heq : p (e x.val) = g (e x.val) := by
    rw [hpe, show g (e x.val) = φ x.val by simp [g]]
    exact EReal.coe_eq_coe_iff.mp he
  have hu : ∀ᶠ y in 𝓝 x.val, w (e y) ≤ φ y := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x,eventually_map]
    exact hut.mono fun _ hy => EReal.coe_le_coe_iff.mp hy
  have hlim : Tendsto e.symm (𝓝 (e x.val)) (𝓝 x.val) := by
    simpa using e.symm.continuous.continuousAt.tendsto (x := e x.val)
  have hm : IsLocalMax (p-g) (e x.val) := by
    change ∀ᶠ z in 𝓝 (e x.val), p z - g z ≤ p (e x.val) - g (e x.val)
    filter_upwards [hpt,hlim.eventually hu] with z hz hz'
    rw [heq,sub_self]
    rw [e.apply_symm_apply] at hz'
    exact sub_nonpos.mpr (hz.trans hz')
  have had := (contact_order hk hkn hp ha hg hm).1.2
  have hic : g ∘ plane ι = φ := funext fun y => by simp [g,e]
  rw [← hic, plane_d2]
  exact had

end Hessian.Reg.Perron
