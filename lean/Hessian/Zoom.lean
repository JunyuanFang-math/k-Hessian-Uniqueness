import Hessian.Mix

/-! Rescaling of an arbitrary local Hessian graph. The local graph is
parameterized by a center and a radius. Each pair records a real volume
representative and a locally finite measure that agree with the data on
that ball. Extensions away from the ball need not be k-convex. -/
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace Hessian.Zoom
open Oscillation Tangent
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {V : Measure X} [V.IsAddHaarMeasure]

def balls (V : Measure X) (l : ℕ) := normalized V 0 (2^l)

omit [BorelSpace X] in
theorem prob (V : Measure X) [V.IsAddHaarMeasure] (l : ℕ) : IsProbabilityMeasure (balls V l) :=
  probability V 0 (by positivity)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem ac (V : Measure X) (l : ℕ) : balls V l ≪ V := by
  intro E hE
  simp [balls,normalized,
    measure_mono_null (inter_subset_left (s := E)) hE, Measure.restrict_apply' measurableSet_ball]

def change (x : X) (s H d : ℝ) (u : X → ℝ) (y : X) := u (x + s • y) / H + d
def factor (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) (s H : ℝ) :=
  (s ^ (Module.finrank ℝ X - 2*k) * H ^ k)⁻¹

def expands (G : X → ℝ → (X → ℝ) → Measure X → Prop)
    (F : ℕ → X → ℝ) (μ : ℕ → Measure X) : Prop :=
  ∀ R > 0, ∀ᶠ m in atTop, G 0 R (F m) (μ m)

/-- The classical inputs on balls, separated from all pairwise
constructions. Compactness and weak continuity are stated for single
sequences on expanding balls. The scale law includes a free constant. -/
structure Theory (V : Measure X) (k : ℕ) (A : (X → ℝ) → Prop)
    (H : (X → ℝ) → Measure X) (G : X → ℝ → (X → ℝ) → Measure X → Prop) : Prop where
  range : 2*k ≤ Module.finrank ℝ X
  scale : ∀ {x r f μ}, G x r f μ → ∀ {s t R : ℝ}, 0 < s → 0 < t → 0 < R → s*R < r →
    ∀ d, G 0 R (change x s t d f) (rescale x s (factor X k s t) μ)
  compact : ∀ {F μ}, expands G F μ → (∀ l j, Integrable (F j) (balls V l)) →
    (∀ l, ∃ C : ℝ, ∀ᶠ j in atTop, (∫ y, |F j y| ∂balls V l) ≤ C) →
    ∃ (φ : ℕ → ℕ) (f : X → ℝ), StrictMono φ ∧ Measurable f ∧ Rescaling.LocalL1 (balls V) (F ∘ φ) f
  weak : ∀ {F μ f}, expands G F μ → Rescaling.LocalL1 (balls V) F f →
    A f ∧ IsLocallyFiniteMeasure (H f) ∧ Vague μ (H f)
  homogeneous : ∀ {f}, A f → ∀ t : ℝ, 0 < t →
    H (fun y => t * f y) = ENNReal.ofReal (t^k) • H f
  shift : ∀ f : X → ℝ, ∀ d : ℝ, H (fun y => f y - d) = H f
  congr : ∀ f g : X → ℝ, (∀ l, f =ᵐ[balls V l] g) → H f = H g

variable {k : ℕ} {A : (X → ℝ) → Prop} {H : (X → ℝ) → Measure X}
    {G : X → ℝ → (X → ℝ) → Measure X → Prop} (T : Theory V k A H G)
    {x : X} {r : ℝ} {u v : X → ℝ} {τ σ : Measure X}

omit [FiniteDimensional ℝ X] [BorelSpace X] [V.IsAddHaarMeasure] in
include T in
theorem change_expands {s t : ℕ → ℝ} (hr : 0 < r) (hu : G x r u τ)
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j) (hs0 : Tendsto s atTop (𝓝 0)) (d : ℕ → ℝ) :
    expands G (fun j => change x (s j) (t j) (d j) u)
      (fun j => rescale x (s j) (factor X k (s j) (t j)) τ) := by
  intro R hR
  have h : Tendsto (fun j => s j * R) atTop (𝓝 0) := by simpa using hs0.mul_const R
  exact (h.eventually (gt_mem_nhds hr)).mono fun j hj => T.scale hu (hs j) (ht j) hR hj _

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem expands.subseq {F : ℕ → X → ℝ} {μ : ℕ → Measure X} {φ : ℕ → ℕ}
    (h : expands G F μ) (hφ : StrictMono φ) : expands G (F ∘ φ) (μ ∘ φ) :=
  fun R hR => hφ.tendsto_atTop.eventually (h R hR)

theorem change_integrable {s t d : ℝ} (hs : 0 < s) (h : LocallyIntegrable u V) (l : ℕ) :
    Integrable (change x s t d u) (balls V l) := by
  let _ := prob V l
  have h1 : Integrable u (normalized V x (s * 2^l)) := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr
      (measure_ball_pos V x (show 0 < s * 2^l by positivity)).ne')
    exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h2 : Integrable (fun y => u (x + s • y)) (balls V l) := by
    have hm : Measurable (fun y : X => x + s • y) :=
      (continuous_const.add (continuous_const.smul continuous_id)).measurable
    apply Integrable.comp_measurable _ hm
    unfold balls
    rw [normalized_map V x hs]
    exact h1
  exact (h2.div_const t).add (integrable_const d)

/-- The two sequences use the same scales and normalization. -/
structure Profile (V : Measure X) (x : X) (u v : X → ℝ) where
  s : ℕ → ℝ
  t : ℕ → ℝ
  m : ℕ → ℝ
  n : ℕ → ℝ
  f : X → ℝ
  g : X → ℝ
  mfmeas : Measurable f
  mgmeas : Measurable g
  hs : ∀ j, 0 < s j
  ht : ∀ j, 0 < t j
  small : Tendsto s atTop (𝓝 0)
  decreasing : StrictAnti s
  scale_eq : ∀ j, t j = D (normalized V x (s j)) u v
  center_left : ∀ j, m j = -(∫ y, u y ∂normalized V x (s j)) / t j
  center_right : ∀ j, n j = -(∫ y, v y ∂normalized V x (s j)) / t j
  hm : ∀ j, 0 ≤ m j
  hn : ∀ j, 0 ≤ n j
  left : Rescaling.LocalL1 (balls V) (fun j => change x (s j) (t j) (m j) u) f
  right : Rescaling.LocalL1 (balls V) (fun j => change x (s j) (t j) (n j) v) g
  mf : ∀ j, (∫ y, change x (s j) (t j) (m j) u y ∂balls V 0) = 0
  mg : ∀ j, (∫ y, change x (s j) (t j) (n j) v y ∂balls V 0) = 0
  unit : ∀ j, (∫ y, |change x (s j) (t j) (m j) u y| ∂balls V 0) +
    (∫ y, |change x (s j) (t j) (n j) v y| ∂balls V 0) = 1
  growth : ∃ C : ℝ, ∀ R ≥ 1, (∫ y, |f y| ∂normalized V 0 R) +
    (∫ y, |g y| ∂normalized V 0 R) ≤ C * Real.sqrt R

include T in
theorem extract (hr : 0 < r) (gu : G x r u τ) (gv : G x r v σ)
    (hu : Measurable u) (hv : Measurable v) (iu : LocallyIntegrable u V) (iv : LocallyIntegrable v V)
    (nu : ∀ y, u y ≤ 0) (nv : ∀ y, v y ≤ 0)
    (hpole : Tendsto (fun i => ∫ y, u y ∂dyads V x r i) atTop atBot) :
    Nonempty (Profile V x u v) := by
  obtain ⟨φ,hφ,hs0,rec⟩ := scales V x hr hu hv
    ((iu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    ((iv.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) hpole
  let s := fun j => radius r (φ j)
  let P := fun j => dyads V x r (φ j)
  let t := fun j => D (P j) u v
  let c := fun w : X → ℝ => fun j => -(∫ y, w y ∂P j) / t j
  let Z := fun w : X → ℝ => fun j => change x (s j) (t j) (c w j) w
  let C := 1 + geom ((2:ℝ)^Module.finrank ℝ X) (Real.sqrt 2)
  have hC : 0 ≤ C := by
    have h2 : 1 < Real.sqrt 2 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    have hr2 := sub_pos.mpr h2
    unfold C geom
    positivity
  have hs (j : ℕ) : 0 < s j := radius_pos hr _
  have ht (j : ℕ) : 0 < t j := (rec j).1
  have hc (w : X → ℝ) (hw : ∀ y, w y ≤ 0) (j : ℕ) : 0 ≤ c w j :=
    div_nonneg (neg_nonneg.mpr (integral_nonpos hw)) (ht j).le
  have he (w : X → ℝ) (j : ℕ) : Z w j = blow V x r (φ j) (t j) w := by
    funext y
    simp only [Z,c,change,blow,centered,s,P,add_div,neg_div,sub_eq_add_neg]
  have hg (l : ℕ) : ∀ᶠ j in atTop,
      (∫ y, |Z u j y| ∂balls V l) + (∫ y, |Z v j y| ∂balls V l) ≤ C * Real.sqrt 2 ^ l := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop l)] with j hj
    rw [he,he]
    exact (rec j).2.2.2.2 l hj
  have hi := fun (w : X → ℝ) (hw : LocallyIntegrable w V) (l j : ℕ) =>
    change_integrable (x := x) (d := c w j) (t := t j) (hs j) hw l
  have hgu := change_expands T hr gu hs ht hs0 (c u)
  have hgv := change_expands T hr gv hs ht hs0 (c v)
  obtain ⟨α,f,hα,hfM,hf⟩ := T.compact hgu (hi u iu) (fun l =>
    ⟨_, (hg l).mono fun j hj => (le_add_of_nonneg_right
      (integral_nonneg (fun _ => abs_nonneg _))).trans hj⟩)
  obtain ⟨β,g,hβ,hgM,hg'⟩ := T.compact (hgv.subseq hα) (fun l j => hi v iv l (α j)) (fun l =>
    ⟨_, (hα.tendsto_atTop.eventually (hg l)).mono fun j hj => (le_add_of_nonneg_left
      (integral_nonneg (fun _ => abs_nonneg _))).trans hj⟩)
  let ψ := α ∘ β
  have hu' : Rescaling.LocalL1 (balls V) (Z u ∘ ψ) f := hf.subseq hβ
  have hv' : Rescaling.LocalL1 (balls V) (Z v ∘ ψ) g := hg'
  have mn (j : ℕ) : (∫ y, Z u (ψ j) y ∂normalized V 0 1) = 0 ∧
      (∫ y, Z v (ψ j) y ∂normalized V 0 1) = 0 ∧
      (∫ y, |Z u (ψ j) y| ∂normalized V 0 1) + (∫ y, |Z v (ψ j) y| ∂normalized V 0 1) = 1 := by
    rw [he,he]
    exact ⟨(rec (ψ j)).2.1,(rec (ψ j)).2.2.1,(rec (ψ j)).2.2.2.1⟩
  have hψ := (hα.comp hβ).tendsto_atTop
  have hlim := limit_normalization V hC hu' hv' (fun j => (mn j).1) (fun j => (mn j).2.1)
    (fun j => (mn j).2.2) (fun l => hψ.eventually (hg l))
  have hrad : StrictAnti (radius r) := by
    refine strictAnti_nat_of_succ_lt fun i => ?_
    have hh := radius_pos hr i
    unfold radius at *
    rw [pow_succ,← mul_assoc]
    linarith
  refine ⟨⟨s ∘ ψ,t ∘ ψ,c u ∘ ψ,c v ∘ ψ,f,g,hfM,hgM,fun j => hs _,fun j => ht _,hs0.comp hψ,
    hrad.comp_strictMono (hφ.comp (hα.comp hβ)),
    fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun j => hc u nu _,fun j => hc v nv _,hu',hv',?_,?_,?_,⟨_,hlim.2.2.2⟩⟩⟩
  · simpa only [balls,pow_zero,Z,Function.comp_apply] using fun j => (mn j).1
  · simpa only [balls,pow_zero,Z,Function.comp_apply] using fun j => (mn j).2.1
  · simpa only [balls,pow_zero,Z,Function.comp_apply] using fun j => (mn j).2.2

end Hessian.Zoom
