import Hessian.BallMass
import Hessian.EstAddition

/-! The distribution bound for a continuous competitor. Both functions can
be nonsmooth. The mass is estimated before passing to density coordinates. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Reg.Perron
variable {n k : ℕ} {Ω : Set (Point n)}

/-- The cost of exceeding the lower function on an open set is bounded by
the total mass of the lower function. -/
private theorem touch_volume (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {u v : FieldOn Ω} (hu : Phi k u) (hv : Phi k v)
    {a d : ℝ} (ha : 0 < a) {S K : Set Ω} (hs : IsOpen S) (hK : IsCompact K)
    (hin : ∀ x ∈ S, u x ≤ ↑(Quadratic.q a d x.val) + v x)
    (hout : ∀ x ∉ K, ↑(Quadratic.q a d x.val) + v x ≤ u x) :
    ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) * dx Ω S ≤ hessianMeasure k u univ := by
  let q : FieldOn Ω := liftField fun x => Quadratic.q a d x.val
  have hq : Phi k q := Quadratic.admissible ho ha.le d
  have h := Addition.phi_sum hk hkn ho hq hv
  have gg := hessian_graph hk hkn ho h
  have gm := hessian_graph hk hkn ho (h.maximum hu)
  have hbal := Integration.graphBalance hk hkn ho gm (hessian_graph hk hkn ho hu) hK
    (fun x hx => sup_eq_right.mpr (hout x hx)) MeasurableSet.univ (subset_univ _)
  have hloc := Approx.graph_open_local hkn ho gm gg hs (fun x hx => sup_eq_left.mpr (hin x hx))
  have hsum : hessianMeasure k q ≤ hessianMeasure k (q+v) :=
    (Measure.le_add_right le_rfl).trans (Addition.measure_sum hk hkn ho
      (hessian_graph hk hkn ho hq) (hessian_graph hk hkn ho hv) gg)
  have he : hessianMeasure k q = ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) • dx Ω :=
    Quadratic.measure_eq ho (fun h => hessian_graph hk hkn ho h) ha.le d
  rw [← smul_eq_mul, ← smul_apply, ← he, ← hbal]
  apply (Measure.le_iff'.mp hsum S).trans
  rw [← Measure.restrict_apply_self,← hloc,Measure.restrict_apply_self]
  exact measure_mono (subset_univ _)

/-- The dyadic integral estimate uses a common quadratic barrier for
each positive level. A bound on the mass is sufficient. -/
theorem touch_layer (hk : 2 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω) [IsFiniteMeasure (dx Ω)]
    {b : ℝ} (hb : 0 < b) :
    ∃ L : ℝ, ∀ p w : Ω → ℝ, Phi k (liftField p) → Phi k (liftField w) →
    Continuous (fun x => max (w x - p x) 0) → (∃ B : ℝ, ∀ x, max (w x - p x) 0 ≤ B) →
    (∀ t : ℝ, 0 < t → IsCompact {x : Ω | p x - w x ≤ Quadratic.q (t*b) (-t) x.val}) →
    ∀ M : ℝ, 0 ≤ M → hessianMeasure k (liftField p) univ ≤ ENNReal.ofReal M →
    (∫ x, max (w x - p x) 0 ∂dx Ω)^k ≤ L * M := by
  obtain ⟨C,hC⟩ := layer_bound (dx Ω) hk
  let D := (2*b)^k * (n.choose k : ℝ)
  have hD : 0 < D := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  refine ⟨C / D, ?_⟩
  intro p w hp hw hc hB hK M hM hm
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply hC _ hc.measurable (fun _ => le_max_right _ _) hB _ (div_nonneg hM hD.le)
  intro t ht
  have hat := mul_pos ht hb
  let S := {x : Ω | t < max (w x - p x) 0}
  have hs : IsOpen S := isOpen_lt continuous_const hc
  have hq := touch_volume (by omega : 1 ≤ k) hkn ho hp hw hat hs (hK t ht) (by
    intro x hx
    change t < max (w x - p x) 0 at hx
    rw [lt_max_iff,or_iff_left (not_lt.mpr ht.le)] at hx
    change (p x : EReal) ≤ ↑(Quadratic.q (t*b) (-t) x.val) + ↑(w x)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,← sub_le_iff_le_add]
    exact (show p x - w x ≤ -t by linarith).trans
      (le_add_of_nonneg_left (mul_nonneg hat.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))))
    (by
      intro x hx
      change ↑(Quadratic.q (t*b) (-t) x.val) + ↑(w x) ≤ (p x : EReal)
      rw [← EReal.coe_add,EReal.coe_le_coe_iff,← le_sub_iff_add_le]
      exact le_of_not_ge hx)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq.trans hm)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hM] at hreal
  apply (le_div_iff₀ hD).mpr
  refine le_trans (le_of_eq ?_) hreal
  unfold D
  rw [show 2 * (t*b) = t * (2*b) by ring,mul_pow]
  change t^k * (dx Ω).real S * _ = _ * (dx Ω).real S
  ring

end Hessian.Reg.Perron
