import Hessian.BallTail
import Hessian.EstAddition

/-! Distribution estimate for the difference of two admissible functions.
The comparison function is the second branch plus a strictly convex quadratic. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
variable {n k : ℕ} {Ω : Set (Point n)}

/-- Control the lower tail of p − w using only the mass of p. -/
theorem pair_tail (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (p w : Point n → ℝ) (hp : ∀ x ∈ Ω, ContDiffAt ℝ 2 p x)
    (ha : ∀ x ∈ Ω, closedCone k (hessian p x))
    (hw : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x)
    (hb : ∀ x ∈ Ω, closedCone k (hessian w x))
    (hi : Integrable (fun x : Ω => F k p x.val) (dx Ω))
    {a : ℝ} (hpos : 0 < a) (d : ℝ)
    (hc : IsCompact {x : Ω | p x.val - w x.val ≤ Quadratic.q a d x.val}) :
    (2*a)^k * (n.choose k : ℝ) * (dx Ω).real {x : Ω | p x.val - w x.val < d} ≤
    ∫ x, F k p x.val ∂dx Ω := by
  let f : FieldOn Ω := fun x => ↑(p x.val)
  let v : FieldOn Ω := fun x => ↑(w x.val)
  let q : FieldOn Ω := liftField fun x => Quadratic.q a d x.val
  have hf : Phi k f := Approx.smooth_phi_on hk hkn hΩ hp ha
  have hv : Phi k v := Approx.smooth_phi_on hk hkn hΩ hw hb
  have hq : Phi k q := Quadratic.admissible hΩ hpos.le d
  have hg := Addition.phi_sum hk hkn hΩ hq hv
  have gp := hessian_graph hk hkn hΩ hf
  have gq := hessian_graph hk hkn hΩ hq
  have gv := hessian_graph hk hkn hΩ hv
  have gg := hessian_graph hk hkn hΩ hg
  have gm := hessian_graph hk hkn hΩ (hg.maximum hf)
  let S := {x : Ω | p x.val - w x.val < d}
  have cp : Continuous (fun x : Ω => p x.val) := continuous_iff_continuousAt.mpr fun x =>
    (hp _ x.property).continuousAt.comp continuous_subtype_val.continuousAt
  have cw : Continuous (fun x : Ω => w x.val) := continuous_iff_continuousAt.mpr fun x =>
    (hw _ x.property).continuousAt.comp continuous_subtype_val.continuousAt
  have ho : IsOpen S := isOpen_lt (cp.sub cw) continuous_const
  have eq : EqOn ((q + v) ⊔ f) (q + v) S := by
    intro x hx
    change p x.val - w x.val < d at hx
    apply sup_eq_left.mpr
    change (p x.val : EReal) ≤ ↑(Quadratic.q a d x.val) + ↑(w x.val)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,← sub_le_iff_le_add]
    exact hx.le.trans (le_add_of_nonneg_left
      (mul_nonneg hpos.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
  have hloc := Approx.graph_open_local hkn hΩ gm gg ho eq
  have hbal := Integration.graphBalance hk hkn hΩ gm gp hc (by
    intro x hx
    apply sup_eq_right.mpr
    change ↑(Quadratic.q a d x.val) + ↑(w x.val) ≤ (p x.val : EReal)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,← le_sub_iff_add_le]
    exact le_of_not_ge hx) MeasurableSet.univ (subset_univ _)
  have hql : hessianMeasure k q S ≤ hessianMeasure k f univ := by
    have hle := Measure.le_iff'.mp (Addition.measure_sum hk hkn hΩ gq gv gg) S
    rw [add_apply] at hle
    apply (le_trans le_self_add hle).trans
    rw [← hbal,← Measure.restrict_apply_self,← hloc,Measure.restrict_apply_self]
    exact measure_mono (subset_univ _)
  have hx : hessianMeasure k q =
      ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) • dx Ω :=
    Quadratic.measure_eq hΩ (fun hv => hessian_graph hk hkn hΩ hv) hpos.le d
  have hw' := gp.weak (fun _ => p) (by
    constructor
    · intro K _
      simp [f]
    · intro K _
      exact Eventually.of_forall fun _ x _ => ⟨hp _ x.property,ha _ x.property⟩)
  have hmass : hessianMeasure k f univ ≤ smoothMeasure k Ω p univ :=
    (hw'.2 _ isOpen_univ).trans_eq (liminf_const _)
  have hn : ∀ x : Ω, 0 ≤ F k p x.val := fun x => ha _ x.property k hk le_rfl
  have hm := hql.trans hmass
  rw [hx,smul_apply,smul_eq_mul,smoothMeasure,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at hm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg hn)] at ht
  exact ht

end Hessian.Reg
