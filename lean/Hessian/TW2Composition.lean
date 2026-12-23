import Hessian.TW2Means

/-! # Lemma 2.5, including the extension across poles -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace TW2

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {M : Mean E → Prop} {U : Set E}
  {m : ℕ} {f : (Fin m → ℝ) → ℝ} {u : Fin m → E → EReal}

omit [MeasurableSpace E] in
private lemma usc_comp {v : Fin m → E → ℝ} (hv : ∀ i, UpperSemicontinuousOn (v i) U)
    (hf : Continuous f) (hm : Monotone f) :
    UpperSemicontinuousOn (fun x => f (fun i => v i x)) U := by
  intro x hx b hb
  have h : Continuous (fun a : ℝ => f (fun i => v i x + a)) :=
    hf.comp (continuous_pi fun i => continuous_const.add continuous_id)
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, f (fun i => v i x + a) < b :=
    (h.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hb))
  obtain ⟨a, ha, hb'⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).and he).exists
  have hp : 0 < a := ha
  have hall : ∀ᶠ y in 𝓝[U] x, ∀ i, v i y < v i x + a :=
    eventually_all.mpr fun i => hv i x hx _ (lt_add_of_pos_right _ hp)
  exact hall.mono fun _ hy => (hm fun i => (hy i).le).trans_lt hb'

lemma submean_comp {v : Fin m → E → ℝ} (hv : ∀ i, Submean M U (v i))
    {a : ℝ} (low : ∀ i, ∀ x ∈ U, a ≤ v i x) (hf : ConvexOn ℝ univ f) (hm : Monotone f) :
    Submean M U (fun x => f (fun i => v i x)) := by
  have hc : Continuous f := hf.locallyLipschitz.continuous
  have hu := usc_comp (fun i => (hv i).usc) hc hm
  refine ⟨hu, fun t ht hs => ?_⟩
  let V := fun x i => v i x
  have hi : Integrable V t.μ := Integrable.of_eval fun i => ((hv i).avg t ht hs).1
  obtain ⟨B, hb⟩ := (hu.mono hs).bddAbove_of_isCompact t.compact
  have hfi : Integrable (f ∘ V) t.μ := by
    refine (integrable_const (|B| + |f (fun _ => a)|)).mono'
      (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
    filter_upwards [t.carried] with x hx
    have h1 : f (V x) ≤ B := hb ⟨x,hx,rfl⟩
    have h2 : f (fun _ => a) ≤ f (V x) := hm fun i => low i x (hs hx)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_abs_self B, abs_nonneg B, neg_le_abs (f (fun _ => a)),
      abs_nonneg (f (fun _ => a))]
  refine ⟨hfi, le_trans (hm ?_) (hf.map_integral_le hc.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hi hfi)⟩
  intro i
  rw [eval_integral (fun j => hi.eval j) i]
  exact ((hv i).avg t ht hs).2

/-- Extend f to arguments with negative infinite entries by the infimum of its
values on simultaneous truncations, from above. -/
def compose (f : (Fin m → ℝ) → ℝ) (u : Fin m → E → EReal) (x : E) : EReal :=
  ⨅ j : ℕ, (f (fun i => cut (-(j : ℝ)) (u i) x) : EReal)

omit [TopologicalSpace E] [MeasurableSpace E] in
theorem compose_finite {x : E} (h : ∀ i, u i x ≠ ⊤) (h' : ∀ i, u i x ≠ ⊥)
    (hm : Monotone f) : compose f u x = (f (fun i => (u i x).toReal) : EReal) := by
  apply le_antisymm
  · have he : ∀ᶠ j : ℕ in atTop, ∀ i, -(j : ℝ) ≤ (u i x).toReal := by
      apply eventually_all.mpr
      intro i
      obtain ⟨n, hn⟩ := exists_nat_ge (-(u i x).toReal)
      filter_upwards [eventually_ge_atTop n] with j hj
      linarith [(Nat.cast_le.mpr hj : (n : ℝ) ≤ j)]
    obtain ⟨j,hj⟩ := he.exists
    apply iInf_le_of_le j
    apply EReal.coe_le_coe_iff.mpr
    apply hm
    intro i
    rw [← EReal.coe_le_coe_iff, cut_eq (h i), max_le_iff]
    exact ⟨EReal.coe_le_coe_iff.mpr (hj i), EReal.le_coe_toReal (h i)⟩
  · refine le_iInf fun j => EReal.coe_le_coe_iff.mpr (hm fun i => ?_)
    rw [← EReal.coe_le_coe_iff, cut_eq (h i), EReal.coe_toReal (h i) (h' i)]
    exact le_max_right _ _

theorem lemma2_5 (hu : ∀ i, Admissible M U (u i))
    (hf : ConvexOn ℝ univ f) (hm : Monotone f) :
    Admissible M U (compose f u) := by
  let v : ℕ → E → EReal := fun j x => ↑(f (fun i => cut (-(j : ℝ)) (u i) x))
  have dec (x) (hx : x ∈ U) : Antitone fun j => v j x := by
    intro p q hpq
    exact EReal.coe_le_coe_iff.mpr (hm fun i =>
      cut_mono ((hu i).finiteAbove x hx) (neg_le_neg (Nat.cast_le.mpr hpq)) le_rfl)
  refine decreasing_limit (v := v) (fun j => ?_) dec (fun x hx => tendsto_atTop_iInf (dec x hx))
  refine (submean_comp (fun i => (hu i).trunc (-(j : ℝ))) (a := -(j : ℝ)) ?_ hf hm).lift
  intro i x hx
  rw [← EReal.coe_le_coe_iff, cut_eq ((hu i).finiteAbove x hx)]
  exact le_max_left _ _

theorem lemma2_5_proper {ν : Measure E} (hu : ∀ i, Admissible M U (u i))
    (hp : ∀ i, ProperAE ν U (u i)) (hf : ConvexOn ℝ univ f) (hm : Monotone f) :
    Admissible M U (compose f u) ∧ ProperAE ν U (compose f u) := by
  refine ⟨lemma2_5 hu hf hm, ?_⟩
  unfold ProperAE at *
  filter_upwards [ae_all_iff.mpr hp] with x hx hxU
  rw [compose_finite (fun i => (hu i).finiteAbove x hxU) (fun i => hx i hxU) hm]
  exact EReal.coe_ne_bot _

end TW2
