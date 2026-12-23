import Hessian.TW2Ellipsoids

/-! Order of the submean representatives. The argument for a single truncation
extends the comparison of representatives in TW2Distribution to inequalities. -/
open Filter Set MeasureTheory Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U : Set (Space n)}

private lemma submean_le_of_ae (hk : 1 ≤ k) (hU : IsOpen U) {f g : Space n → ℝ}
    (hf : Submean (Tests n k) U f) (hg : UpperSemicontinuousOn g U)
    (hle : f ≤ᵐ[volume.restrict U] g) {x} (hx : x ∈ U) : f x ≤ g x := by
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hnear := hg x hx c hc
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hnear
  obtain ⟨t, ht, heq, hs⟩ := small_ellipsoids (1 : Mat n) Matrix.PosDef.one x
    (U ∩ {y | g y < c}) (inter_mem (hU.mem_nhds hx) hnear)
  obtain ⟨hi, hl⟩ := hf.avg t ⟨1, Dual.one hk, Matrix.PosDef.one, ht⟩
    (hs.trans inter_subset_left)
  rw [heq] at hl
  have hu := (ae_restrict_iff' hU.measurableSet).mp hle
  have hfc : f ≤ᵐ[t.μ] (fun _ => c) := by
    filter_upwards [t.carried, hu.filter_mono ht.1.ae_le] with y hy hy'
    exact (hy' (hs hy).1).trans (le_of_lt (hs hy).2)
  have hb : (∫ y, f y ∂t.μ) ≤ c := by
    simpa using integral_mono_ae hi (integrable_const c) hfc
  exact hc'.not_ge (hl.trans hb)

/-- An almost everywhere inequality of submean representatives holds everywhere,
including the points where a representative takes the value minus infinity. -/
theorem KConvex.le_of_ae (hk : 1 ≤ k) (hU : IsOpen U) {u v : Space n → EReal}
    (hu : KConvex k U u) (hv : KConvex k U v) (hle : u ≤ᵐ[volume.restrict U] v) :
    ∀ x ∈ U, u x ≤ v x := by
  intro x hx
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hcut : cut a u ≤ᵐ[volume.restrict U] cut a v := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hle] with y hy hy'
    exact cut_mono (hv.finiteAbove y hy) le_rfl hy'
  have hc := submean_le_of_ae hk hU (hu.trunc a) (hv.trunc a).usc hcut hx
  rw [← EReal.coe_le_coe_iff, cut_eq (hu.finiteAbove x hx), cut_eq (hv.finiteAbove x hx),
    max_eq_right ha'.le, max_eq_left ha.le] at hc
  exact ha'.not_ge hc

end TW2
