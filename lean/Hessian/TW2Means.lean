import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The submean formulation of Section 2

The family of means is a parameter. In particular, one may take the ellipsoids
associated with positive definite elements of the polar cone. We allow poles
by testing all lower truncations. This avoids assigning a finite integral to
a function identically minus infinity. No regularization theorem is assumed
in the proofs of decreasing stability or composition.
-/
noncomputable section
open Set Filter MeasureTheory Topology
namespace TW2

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A probability measure carried by a compact set containing the centre. -/
structure Mean (E : Type*) [TopologicalSpace E] [MeasurableSpace E] where
  x : E
  K : Set E
  xmem : x ∈ K
  compact : IsCompact K
  μ : Measure E
  prob : IsProbabilityMeasure μ
  carried : ∀ᵐ y ∂μ, y ∈ K

attribute [instance] Mean.prob

structure Submean (M : Mean E → Prop) (U : Set E) (v : E → ℝ) : Prop where
  usc : UpperSemicontinuousOn v U
  avg : ∀ t : Mean E, M t → t.K ⊆ U → Integrable v t.μ ∧ v t.x ≤ ∫ y, v y ∂t.μ

/-- Truncate below at a real level. Only applied where the value is below +∞. -/
def cut (a : ℝ) (u : E → EReal) (x : E) : ℝ := (max (a : EReal) (u x)).toReal

structure Admissible (M : Mean E → Prop) (U : Set E) (u : E → EReal) : Prop where
  finiteAbove : ∀ x ∈ U, u x ≠ ⊤
  trunc : ∀ a : ℝ, Submean M U (cut a u)

/-- Finiteness almost everywhere, as holds for proper subharmonic functions. -/
def ProperAE (ν : Measure E) (U : Set E) (u : E → EReal) :=
  ∀ᵐ x ∂ν, x ∈ U → u x ≠ ⊥

variable {M : Mean E → Prop} {U : Set E}

omit [TopologicalSpace E] [MeasurableSpace E] in
lemma cut_eq {a : ℝ} {u : E → EReal} {x : E} (h : u x ≠ ⊤) :
    (cut a u x : EReal) = max (a : EReal) (u x) :=
  EReal.coe_toReal (max_lt (EReal.coe_lt_top _) (lt_top_iff_ne_top.mpr h)).ne
    ((EReal.bot_lt_coe a).trans_le (le_max_left _ _)).ne'

omit [TopologicalSpace E] [MeasurableSpace E] in
lemma cut_mono {a b : ℝ} {u v : E → EReal} {x : E}
    (hb : v x ≠ ⊤) (hab : a ≤ b) (huv : u x ≤ v x) : cut a u x ≤ cut b v x := by
  have ha := (huv.trans_lt (lt_top_iff_ne_top.mpr hb)).ne
  rw [← EReal.coe_le_coe_iff, cut_eq ha, cut_eq hb]
  exact max_le_max (EReal.coe_le_coe_iff.mpr hab) huv

lemma Submean.maxConst {v : E → ℝ} (hv : Submean M U v) (a : ℝ) :
    Submean M U (fun x => max a (v x)) := by
  refine ⟨?_, fun t ht hs => ?_⟩
  · exact (continuous_const.max continuous_id).comp_upperSemicontinuousOn hv.usc
      (fun _ _ h => max_le_max le_rfl h)
  obtain ⟨hi, hle⟩ := hv.avg t ht hs
  have hc : Integrable (fun _ : E => a) t.μ := integrable_const _
  have hmax : Integrable (fun x => max a (v x)) t.μ := hc.sup hi
  refine ⟨hmax, max_le ?_ (hle.trans (integral_mono hi hmax fun _ => le_max_right _ _))⟩
  simpa using integral_mono hc hmax (fun _ => le_max_left _ _)

lemma Submean.lift {v : E → ℝ} (hv : Submean M U v) :
    Admissible M U (fun x => (v x : EReal)) := by
  refine ⟨fun _ _ => EReal.coe_ne_top _, fun a => ?_⟩
  have he : cut a (fun x => (v x : EReal)) = (fun x => max a (v x)) := by
    funext x
    rcases le_total a (v x) with h | h
    · simp [cut, max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
    · simp [cut, max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]
  rw [he]
  exact hv.maxConst a

/-- The analytic step in decreasing stability, at a fixed truncation level. -/
lemma submean_limit {v : ℕ → E → ℝ} {w : E → ℝ} {a : ℝ}
    (hv : ∀ j, Submean M U (v j))
    (lo : ∀ j, ∀ x ∈ U, a ≤ v j x)
    (dec : ∀ x ∈ U, Antitone fun j => v j x)
    (lim : ∀ x ∈ U, Tendsto (fun j => v j x) atTop (𝓝 (w x))) :
    Submean M U w := by
  have below (j : ℕ) (x) (hx : x ∈ U) : w x ≤ v j x :=
    le_of_tendsto (lim x hx) ((eventually_ge_atTop j).mono fun _ h => dec x hx h)
  refine ⟨?_, fun t ht hs => ?_⟩
  · intro x hx b hb
    obtain ⟨j,hj⟩ := ((lim x hx).eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hv j).usc x hx b hj, self_mem_nhdsWithin] with y hy hyU
    exact (below j y hyU).trans_lt hy
  have hi (j) := ((hv j).avg t ht hs).1
  let B := fun x => |v 0 x| + |a|
  have hB : Integrable B t.μ := (hi 0).abs.add (integrable_const _)
  have bd (j) : ∀ᵐ x ∂t.μ, ‖v j x‖ ≤ B x := by
    filter_upwards [t.carried] with x hx
    rw [Real.norm_eq_abs, abs_le]
    dsimp [B]
    have := lo j x (hs hx)
    have h1 : v j x ≤ v 0 x := dec x (hs hx) (Nat.zero_le j)
    constructor <;> linarith [le_abs_self (v 0 x), abs_nonneg (v 0 x), neg_le_abs a, abs_nonneg a]
  have hl : ∀ᵐ x ∂t.μ, Tendsto (fun j => v j x) atTop (𝓝 (w x)) :=
    t.carried.mono fun x hx => lim x (hs hx)
  have meas (j) := (hi j).aestronglyMeasurable
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae _ meas hl) ?_, ?_⟩
  · filter_upwards [hl, ae_all_iff.mpr bd] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  · exact le_of_tendsto_of_tendsto (lim _ (hs t.xmem))
      (tendsto_integral_of_dominated_convergence B meas hB bd hl)
      (Eventually.of_forall fun j => ((hv j).avg t ht hs).2)

/-- Decreasing limits may be identically minus infinity. -/
theorem decreasing_limit {v : ℕ → E → EReal} {u : E → EReal}
    (hv : ∀ j, Admissible M U (v j))
    (dec : ∀ x ∈ U, Antitone fun j => v j x)
    (lim : ∀ x ∈ U, Tendsto (fun j => v j x) atTop (𝓝 (u x))) :
    Admissible M U u := by
  have fin (x) (hx : x ∈ U) : u x ≠ ⊤ := by
    have h : u x ≤ v 0 x := le_of_tendsto (lim x hx)
      (Eventually.of_forall fun j => dec x hx (Nat.zero_le j))
    exact (h.trans_lt (lt_top_iff_ne_top.mpr ((hv 0).finiteAbove x hx))).ne
  refine ⟨fin, fun a => submean_limit (a := a) (fun j => (hv j).trunc a) ?_ ?_ ?_⟩
  · intro j x hx
    rw [← EReal.coe_le_coe_iff, cut_eq ((hv j).finiteAbove x hx)]
    exact le_max_left _ _
  · intro x hx i j hij
    exact cut_mono ((hv i).finiteAbove x hx) le_rfl (dec x hx hij)
  · intro x hx
    have h := (tendsto_const_nhds (x := (a : EReal))).max (lim x hx)
    exact (EReal.tendsto_toReal
      (max_lt (EReal.coe_lt_top a) (lt_top_iff_ne_top.mpr (fin x hx))).ne
      ((EReal.bot_lt_coe a).trans_le (le_max_left _ _)).ne').comp h

end TW2
