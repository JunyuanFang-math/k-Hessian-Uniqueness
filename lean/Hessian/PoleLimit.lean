import Hessian.Zoom
import Hessian.Liouville

/-! The single-pole argument in §4, including the bounded alternative.
Here A denotes the class of entire admissible volume representatives,
and P records their poles in the upper semicontinuous representative. -/
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace Hessian.Zoom
open Oscillation Tangent Rescaling
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {V : Measure X} [V.IsAddHaarMeasure]
    {k : ℕ} {A : (X → ℝ) → Prop} {H : (X → ℝ) → Measure X}
    {G : X → ℝ → (X → ℝ) → Measure X → Prop}
    {x : X} {r : ℝ} {u v : X → ℝ} {τ σ ξ ν β : Measure X} {ρ : ℕ → Measure X}

def maxAt (u v : X → ℝ) (i : ℕ) (y : X) := max (u y) (multiplier i * v y)

/-- The only Liouville conclusion needed at a common pole. -/
structure OnUnit (V : Measure X) (H : (X → ℝ) → Measure X) (A : (X → ℝ) → Prop) : Prop where
  on_unit : ∀ {u : X → ℝ}, A u → H u = 0 →
    (∃ C : ℝ, ∀ R ≥ (1 : ℝ), (∫ x, |u x| ∂normalized V 0 R) ≤ C * Real.sqrt R) →
    ∃ c : ℝ, ∀ᵐ x ∂normalized V 0 1, u x = c

namespace Profile

variable (W : Profile V x u v)

def U (j : ℕ) := change x (W.s j) (W.t j) (W.m j) u
def Z (j : ℕ) := change x (W.s j) (W.t j) (W.n j) v
def c (k j : ℕ) := factor X k (W.s j) (W.t j)

omit [FiniteDimensional ℝ X] [BorelSpace X] [V.IsAddHaarMeasure] in
theorem cp (k j : ℕ) : 0 ≤ W.c k j := by
  unfold c factor
  have := W.hs j
  have := W.ht j
  positivity

omit [FiniteDimensional ℝ X] [BorelSpace X] [V.IsAddHaarMeasure] in
theorem max_eq (i j : ℕ) (d : ℝ) (y : X) :
    max (W.U j y - W.m j) (multiplier i * (W.Z j y - W.n j)) + d =
    change x (W.s j) (W.t j) d (maxAt u v i) y := by
  simp only [U,Z,change,add_sub_cancel_right,maxAt]
  rw [← mul_div_assoc]
  rcases le_total (u (x + W.s j • y)) (multiplier i * v (x + W.s j • y)) with h|h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (W.ht j).le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (W.ht j).le)]

variable (T : Theory V k A H G) (L : OnUnit V H A)
  [IsLocallyFiniteMeasure ν]

include T L in
theorem tangent [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    (hr : 0 < r) (gu : G x r u τ) (gv : G x r v σ)
    (hτ : Good τ ν x) (hσ : Good σ ν x) (hle : ν ≤ τ) (ha : 1 ≤ density τ ν x) :
    A W.f ∧ A W.g ∧ ∃ β : Measure X, IsLocallyFiniteMeasure β ∧ β ≠ 0 ∧
      Vague (fun j => rescale x (W.s j) (W.c k j) ν) β ∧
      H W.f = ENNReal.ofReal (density τ ν x) • β ∧
      H W.g = ENNReal.ofReal (density σ ν x) • β := by
  let _ := prob V 0
  obtain ⟨hf, hff, hμ⟩ := T.weak (change_expands T hr gu W.hs W.ht W.small W.m) W.left
  obtain ⟨hg, hgg, hζ⟩ := T.weak (change_expands T hr gv W.hs W.ht W.small W.n) W.right
  let _ := hff
  let _ := hgg
  obtain ⟨C,hC⟩ := W.growth
  have ef : H W.f = 0 → ∃ c : ℝ, ∀ᵐ y ∂balls V 0, W.f y = c := by
    intro he
    simp only [balls,pow_zero]
    exact L.on_unit hf he ⟨C,fun R hR => (le_add_of_nonneg_right
      (integral_nonneg (fun _ => abs_nonneg _))).trans (hC R hR)⟩
  have eg : H W.g = 0 → ∃ c : ℝ, ∀ᵐ y ∂balls V 0, W.g y = c := by
    intro he
    simp only [balls,pow_zero]
    exact L.on_unit hg he ⟨C,fun R hR => (le_add_of_nonneg_left
      (integral_nonneg (fun _ => abs_nonneg _))).trans (hC R hR)⟩
  obtain ⟨β,hfin,hne,hb,h1,h2,_⟩ := nonzero_pair (H := H) hτ hσ hle (one_pos.trans_le ha)
    W.hs W.small (W.cp k) W.left W.right W.mf W.mg W.unit hμ hζ ef eg
  exact ⟨hf,hg,β,hfin,hne,hb,h1,h2⟩

omit [V.IsAddHaarMeasure] in
include T in
theorem max_limits [IsLocallyFiniteMeasure β] [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (hr : 0 < r) (hmax : ∀ i, G x r (maxAt u v i) (ρ i)) (hρ : ∀ i, Good (ρ i) ν x)
    (hb : Vague (fun j => rescale x (W.s j) (W.c k j) ν) β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    IdentifiesMax (balls V) H β (W.U ∘ φ) (W.Z ∘ φ) (W.m ∘ φ) (W.n ∘ φ)
      multiplier (fun i => density (ρ i) ν x) := by
  apply identifies_max ρ hρ W.hs W.small (W.cp k) hb φ hφ
  intro i d w hw
  simp only [uncenteredMax,Function.comp_apply,W.max_eq] at hw
  exact (T.weak (change_expands T hr (hmax i) (fun j => W.hs (φ j)) (fun j => W.ht (φ j))
    (W.small.comp hφ.tendsto_atTop) d) hw).2

include T in
theorem mix_limit [IsLocallyFiniteMeasure β] [IsLocallyFiniteMeasure ξ]
    (hf : A W.f) (hg : A W.g) (translate : ∀ {w}, A w → ∀ t : ℝ, A (fun y => w y - t))
    (hr : 0 < r) (hmix : G x r (mix u v) ξ) (hξ : Good ξ ν x)
    (nu : ∀ y, u y ≤ 0) (nv : ∀ y, v y ≤ 0)
    (hb : Vague (fun j => rescale x (W.s j) (W.c k j) ν) β)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {M N : ℝ}
    (hm : Tendsto (W.m ∘ φ) atTop (𝓝 M)) (hn : Tendsto (W.n ∘ φ) atTop (𝓝 N)) :
    let f := fun y => W.f y - M
    let g := fun y => W.g y - N
    A f ∧ A g ∧ (∀ l, ∀ᵐ y ∂balls V l, f y ≤ 0) ∧ (∀ l, ∀ᵐ y ∂balls V l, g y ≤ 0) ∧
      H (mix f g) = ENNReal.ofReal (density ξ ν x) • β := by
  let _ : ∀ l, IsFiniteMeasure (balls V l) := fun l => by let _ := prob V l; infer_instance
  have hp := (W.left.subseq hφ).sub_constants hm
  have hq := (W.right.subseq hφ).sub_constants hn
  simp only [Function.comp_apply, change, add_sub_cancel_right] at hp hq
  have hl := hp.mixed hq (fun j y => div_nonpos_of_nonpos_of_nonneg (nu _) (W.ht _).le)
    (fun j y => div_nonpos_of_nonpos_of_nonneg (nv _) (W.ht _).le)
  have hex := change_expands T hr hmix (fun j => W.hs (φ j)) (fun j => W.ht (φ j))
    (W.small.comp hφ.tendsto_atTop) (fun _ => 0)
  have he (j : ℕ) : change x (W.s (φ j)) (W.t (φ j)) 0 (mix u v) =
      mix (fun y => u (x + W.s (φ j) • y) / W.t (φ j))
          (fun y => v (x + W.s (φ j) • y) / W.t (φ j)) := by
    funext y
    rw [change, add_zero, mix_scale _ _ _ (W.ht _)]
    rfl
  simp_rw [he] at hex
  obtain ⟨_,hfin,hlim⟩ := T.weak hex hl
  let _ := hfin
  let _ := scaled_finite β (density ξ ν x)
  have hlim' : Vague (fun j => rescale x (W.s (φ j)) (W.c k (φ j)) ξ)
      (ENNReal.ofReal (density ξ ν x) • β) := fun f hf hfc =>
    ((hξ.transfer W.hs W.small (W.cp k) hb) f hf hfc).comp hφ.tendsto_atTop
  exact ⟨translate hf M, translate hg N,
    hp.nonpos (fun j y => div_nonpos_of_nonpos_of_nonneg (nu _) (W.ht _).le),
    hq.nonpos (fun j y => div_nonpos_of_nonpos_of_nonneg (nv _) (W.ht _).le),
    hlim.unique hlim'⟩

end Profile

/-- The two extra ingredients in the bounded alternative. Off the common
pole set, the first is exactly the away-from-poles consequence of Lemma 2.1.
The second is the use of Lemma 3.1, kept separate from compactness. -/
structure Entire (V : Measure X) (k : ℕ) (A : (X → ℝ) → Prop)
    (H : (X → ℝ) → Measure X) (P : (X → ℝ) → Set X) : Prop where
  translate : ∀ {f}, A f → ∀ d : ℝ, A (fun y => f y - d)
  measurable : ∀ {f}, A f → MeasurableSet (P f)
  away : ∀ {f g}, A f → A g → ∀ t : ℝ, 0 < t → ∀ μ : Measure X,
    μ ≤ H f → μ ≤ H (fun y => t * g y) →
    μ.restrict (P f ∩ P g)ᶜ ≤ H (fun y => max (f y) (t * g y))
  strict : ∀ {f}, A f → H f ≠ 0 → (∀ l, ∀ᵐ x ∂balls V l, f x ≤ 0) →
    ∀ᵐ x ∂V, f x < 0

def Rigidity (V : Measure X) (A : (X → ℝ) → Prop)
    (H : (X → ℝ) → Measure X) (P : (X → ℝ) → Set X) : Prop :=
  ∀ {f g}, A f → A g → Measurable f → Measurable g → (∀ᵐ y ∂V, f y < 0) → (∀ᵐ y ∂V, g y < 0) →
    H (mix f g) (P f ∪ P g)ᶜ = 0 → ∃ c : ℝ, 0 < c ∧ ∀ᵐ y ∂V, f y = c * g y

variable {P : (X → ℝ) → Set X} (T : Theory V k A H G) (L : OnUnit V H A)
    (E : Entire V k A H P) (D : Rigidity V A H P)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem nonzero_of_multiple {b : ℝ} (hb : 1 ≤ b) (hβ : β ≠ 0)
    (he : τ = ENNReal.ofReal b • β) : τ ≠ 0 := by
  intro hz
  have he' := congrArg (fun μ : Measure X => μ Set.univ) (he.symm.trans hz)
  simp only [smul_apply,smul_eq_mul,FunLike.coe_zero,Pi.zero_apply] at he'
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (one_pos.trans_le hb)).ne'
    (Measure.measure_univ_ne_zero.mpr hβ)) he'

include T L E D in
theorem pole_data [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure ξ] [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (W : Profile V x u v) (hr : 0 < r) (gu : G x r u τ) (gv : G x r v σ)
    (hmax : ∀ i, G x r (maxAt u v i) (ρ i)) (hmix : G x r (mix u v) ξ)
    (nu : ∀ y, u y ≤ 0) (nv : ∀ y, v y ≤ 0)
    (hτ : Good τ ν x) (hσ : Good σ ν x) (hξ : Good ξ ν x) (hρ : ∀ i, Good (ρ i) ν x)
    (hle : ν ≤ τ) (ha : 1 ≤ density τ ν x) (hb : 1 ≤ density σ ν x) :
    TangentData k multiplier (fun i => density (ρ i) ν x) (density τ ν x) (density σ ν x) := by
  let _ : ∀ l, IsFiniteMeasure (balls V l) := fun l => by let _ := prob V l; infer_instance
  obtain ⟨hf,hg,β,hfin,hne,hlim,h1,h2⟩ := W.tangent T L hr gu gv hτ hσ hle ha
  let _ := hfin
  have hβ := Measure.measure_univ_ne_zero.mpr hne
  refine tangent_data_of_limits W.left W.right hβ (zero_le_one.trans ha)
    (zero_le_one.trans hb) (fun i => (multiplier_range i).1) (fun _ => ENNReal.toReal_nonneg)
    W.hm W.hn h1 h2 (T.homogeneous hg) T.shift (W.max_limits T hr hmax hρ hlim) ?_
  intro φ M N hφ hm hn
  obtain ⟨hf',hg',nf,ng,haux⟩ := W.mix_limit T hf hg E.translate hr hmix hξ nu nv hlim hφ hm hn
  refine ⟨_, ⟨⟨(E.measurable hf').inter (E.measurable hg'),ng,T.homogeneous hg',
    T.congr,E.away hf' hg',⟨_,haux⟩⟩,?_⟩⟩
  intro hc
  have hsub : (P (fun y => W.f y - M) ∩ P (fun y => W.g y - N)) ⊆
      (P (fun y => W.f y - M) ∪ P (fun y => W.g y - N)) := fun _ hy => Or.inl hy.1
  obtain ⟨c,hc',eq⟩ := D hf' hg' (W.mfmeas.sub measurable_const)
    (W.mgmeas.sub measurable_const)
    (E.strict hf' (nonzero_of_multiple ha hne ((T.shift _ _).trans h1)) nf)
    (E.strict hg' (nonzero_of_multiple hb hne ((T.shift _ _).trans h2)) ng)
    (measure_mono_null (compl_subset_compl.mpr hsub) hc)
  exact ⟨c,hc',fun l => eq.filter_mono (ac V l).ae_le⟩

/-- Local data on a patch. The real functions are nonpositive extensions,
and the graph law is required only near points of S. The extended
representative z records the poles, also when S is volume-null. -/
structure Patch (V : Measure X) (G : X → ℝ → (X → ℝ) → Measure X → Prop)
    (u v : X → ℝ) (τ σ ξ : Measure X) (ρ : ℕ → Measure X) (S : Set X) : Prop where
  left : Measurable u
  right : Measurable v
  intLeft : LocallyIntegrable u V
  intRight : LocallyIntegrable v V
  signLeft : ∀ x, u x ≤ 0
  signRight : ∀ x, v x ≤ 0
  localData : ∀ x ∈ S, ∃ r > 0, G x r u τ ∧ G x r v σ ∧ G x r (mix u v) ξ ∧
    (∀ i, G x r (maxAt u v i) (ρ i)) ∧
    ∃ z : X → EReal, UpperSemicontinuousAt z x ∧ z x = ⊥ ∧
      ∀ᵐ y ∂V.restrict (ball x r), (u y : EReal) = z y

variable {S : Set X}
    [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure ξ] [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (patch : Patch V G u v τ σ ξ ρ S) (hS : MeasurableSet S) (hu : ν ≤ τ) (hv : ν ≤ σ)

include T L E D patch hS hu hv in
theorem ae_data :
    ∀ᵐ x ∂ν.restrict S, 1 ≤ density τ ν x ∧ 1 ≤ density σ ν x ∧
      TangentData k multiplier (fun i => density (ρ i) ν x) (density τ ν x) (density σ ν x) := by
  have hall : ∀ᵐ x ∂ν, ∀ i, Good (ρ i) ν x := ae_all_iff.mpr fun i => ae_good _ _
  apply (ae_restrict_iff' hS).mpr
  filter_upwards [ae_good τ ν, ae_good σ ν, ae_good ξ ν, hall, ae_density_ge_one hu,
    ae_density_ge_one hv] with x hτ hσ hξ hρ ha hb
  intro hx
  obtain ⟨r,hr,gu,gv,gm,gmax,z,hz,hpole,hrep⟩ := patch.localData x hx
  have hi : IntegrableOn u (ball x r) V :=
    (patch.intLeft.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpol := pole_means V x hr hi hz hpole hrep
  obtain ⟨W⟩ := extract T hr gu gv patch.left patch.right patch.intLeft patch.intRight
    patch.signLeft patch.signRight hpol
  exact ⟨ha,hb,pole_data T L E D W hr gu gv gmax gm patch.signLeft patch.signRight
    hτ hσ hξ hρ hu ha hb⟩

include T L E D patch hS hu hv in
theorem sharp :
    ∀ᵐ x ∂ν.restrict S, Set.Subsingleton
      {i | density (ρ i) ν x < min (density τ ν x) (multiplier i ^ k * density σ ν x)} := by
  filter_upwards [ae_data T L E D patch hS hu hv] with x hx
  exact sharp_density multiplier_strict.injective hx.2.2

include T L E D patch hS hu hv in
theorem on_poles {μ : Measure X} (hupper : UpperOnCompacts ρ μ) :
    ν.restrict S ≤ μ := by
  apply recover_on_poles hS hupper (fun i => (ρ i).rnDeriv ν)
    (fun i => (ρ i).measurable_rnDeriv ν) (fun i => (ρ i).withDensity_rnDeriv_le ν)
  filter_upwards [ae_data T L E D patch hS hu hv] with x hx
  apply (density_liminf multiplier_range multiplier_limit hx.1 hx.2.1 hx.2.2).trans
  exact liminf_le_liminf (Eventually.of_forall (fun _ => ENNReal.ofReal_toReal_le))

include T L E D patch hS hu hv in
theorem local_maximum {μ : Measure X} (hupper : UpperOnCompacts ρ μ)
    (away : ν.restrict Sᶜ ≤ μ) : ν ≤ μ :=
  glue hS (on_poles T L E D patch hS hu hv hupper) away

end Hessian.Zoom
