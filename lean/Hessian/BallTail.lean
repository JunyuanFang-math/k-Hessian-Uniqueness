import Hessian.EstGraph
import Hessian.Quadratic
import Hessian.Integration
import Hessian.ApproxOpen
import Hessian.ApproxSmoothPhi

/-! A distribution estimate for the zero-boundary problem in Lemma 4.3.
Only locality on open sets and mass balance for compact perturbations are used. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
variable {n k : ℕ} {Ω : Set (Point n)}

/-- Compare with a quadratic strictly below the boundary values. -/
theorem quadratic_tail (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (p : Point n → ℝ) (hp : ∀ x ∈ Ω, ContDiffAt ℝ 2 p x)
    (ha : ∀ x ∈ Ω, closedCone k (hessian p x))
    (hi : Integrable (fun x : Ω => F k p x.val) (dx Ω))
    {a : ℝ} (hpos : 0 < a) (d : ℝ)
    (hc : IsCompact {x : Ω | p x.val ≤ Quadratic.q a d x.val}) :
    (2*a)^k * (n.choose k : ℝ) * (dx Ω).real {x : Ω | p x.val < d} ≤
    ∫ x, F k p x.val ∂dx Ω := by
  let f : FieldOn Ω := fun x => ↑(p x.val)
  let g : FieldOn Ω := liftField fun x => Quadratic.q a d x.val
  have hf : Phi k f := Approx.smooth_phi_on hk hkn hΩ hp ha
  have hg : Phi k g := Quadratic.admissible hΩ hpos.le d
  have gp := hessian_graph hk hkn hΩ hf
  have gq := hessian_graph hk hkn hΩ hg
  have gm := hessian_graph hk hkn hΩ (hg.maximum hf)
  let S := {x : Ω | p x.val < d}
  have ho : IsOpen S := isOpen_lt (show Continuous (fun x : Ω => p x.val) from
    continuous_iff_continuousAt.mpr fun x => (hp _ x.property).continuousAt.comp
      continuous_subtype_val.continuousAt) continuous_const
  have eq : EqOn (g ⊔ f) g S := by
    intro x hx
    change p x.val < d at hx
    apply sup_eq_left.mpr
    apply EReal.coe_le_coe_iff.mpr
    exact hx.le.trans (le_add_of_nonneg_left
      (mul_nonneg hpos.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
  have hloc := Approx.graph_open_local hkn hΩ gm gq ho eq
  have hbal := Integration.graphBalance hk hkn hΩ gm gp hc (by
    intro x hx
    apply sup_eq_right.mpr
    exact EReal.coe_le_coe_iff.mpr (le_of_not_ge hx)) MeasurableSet.univ (subset_univ _)
  have hq : hessianMeasure k g S ≤ hessianMeasure k f univ := by
    rw [← hbal, ← Measure.restrict_apply_self, ← hloc, Measure.restrict_apply_self]
    exact measure_mono (subset_univ _)
  have hx : hessianMeasure k g =
      ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) • dx Ω :=
    Quadratic.measure_eq hΩ (fun hv => hessian_graph hk hkn hΩ hv) hpos.le d
  have hw := gp.weak (fun _ => p) (by
    constructor
    · intro K _
      simp [f]
    · intro K _
      exact Eventually.of_forall fun _ x _ => ⟨hp _ x.property,ha _ x.property⟩)
  have hmass : hessianMeasure k f univ ≤ smoothMeasure k Ω p univ :=
    (hw.2 _ isOpen_univ).trans_eq (liminf_const _)
  have hn : ∀ x : Ω, 0 ≤ F k p x.val := fun x => ha _ x.property k hk le_rfl
  have hb := hq.trans hmass
  rw [hx,smul_apply,smul_eq_mul,smoothMeasure,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at hb
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg hn)] at ht
  exact ht

end Hessian.Reg
