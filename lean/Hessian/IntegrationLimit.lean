import Hessian.LocalLaws
import Hessian.SmoothIBP
import Mathlib.MeasureTheory.Integral.Layercake

/-! The approximation step of Lemma 2.2. Work on compact neighborhoods
strictly inside the domain. Neither the limiting measures nor their
smooth approximations are required to have finite total mass. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.IntegrationLimit

section Weak
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  {a b : ℕ → Measure X} {μ ν : Measure X} {f : X → ℝ} {L : Set X}

omit [BorelSpace X] in
private theorem bound (h : LocalWeak a μ) (hL : IsCompact L) (hf : μ L ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ i in atTop, a i L ≤ C := by
  have hc : μ L + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hf, ENNReal.one_ne_top⟩
  refine ⟨μ L + 1, hc, ?_⟩
  have hl : μ L < μ L + 1 := ENNReal.lt_add_right hf one_ne_zero
  exact (((limsup_le_iff).mp (h.1 L hL)) _ hl).mono fun _ hi => hi.le

/-- Lower bound for continuous nonnegative weights on open sets. -/
theorem lower (h : LocalWeak a μ) (hf : Continuous f) (hp : 0 ≤ f) {U : Set X}
    (hu : IsOpen U) :
    (∫⁻ x in U, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun i => ∫⁻ x in U, ENNReal.ofReal (f x) ∂a i) atTop := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hp) hf.aemeasurable]
  refine le_trans ?_ (lintegral_liminf_le (f := fun i (t : ℝ) =>
    (a i).restrict U {x | t < f x}) (fun _ =>
      Antitone.measurable (fun _ _ hst => measure_mono fun _ hx => lt_of_le_of_lt hst hx)))
  apply lintegral_mono
  intro t
  simp only [Measure.restrict_apply' hu.measurableSet]
  exact h.2 _ ((isOpen_lt continuous_const hf).inter hu)

/-- Upper bound for continuous nonnegative weights on compact sets.
Truncating the distribution functions removes any bound on an initial
segment of the sequence. -/
theorem upper (h : LocalWeak a μ) (hf : Continuous f) (hp : 0 ≤ f)
    (hL : IsCompact L) (hm : μ L ≠ ∞) :
    limsup (fun i => ∫⁻ x in L, ENNReal.ofReal (f x) ∂a i) atTop ≤
      ∫⁻ x in L, ENNReal.ofReal (f x) ∂μ := by
  obtain ⟨C,hc,hC⟩ := bound h hL hm
  obtain ⟨D,hD⟩ := (hL.image hf).bddAbove
  let q (i : ℕ) (t : ℝ) := min ((a i).restrict L {x | t ≤ f x}) C
  let W := (Ioc 0 D).indicator (fun _ => C)
  have hw : (∫⁻ t in Ioi 0, W t) ≠ ∞ := by
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      Real.volume_Ioc]
    exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have he (i : ℕ) : Measurable (q i) :=
    Antitone.measurable (fun _ _ hst => min_le_min (measure_mono fun _ hx => le_trans hst hx) le_rfl)
  have hW (i : ℕ) : q i ≤ᵐ[volume.restrict (Ioi 0)] W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases htD : t ≤ D
    · rw [show W t = C from indicator_of_mem (show t ∈ Ioc 0 D from ⟨ht,htD⟩) _]
      exact min_le_right _ _
    have h0 : {x | t ≤ f x} ∩ L = ∅ := eq_empty_of_forall_notMem fun x hx =>
      htD (le_trans hx.1 (hD (mem_image_of_mem f hx.2)))
    simp [q,Measure.restrict_apply' hL.measurableSet,h0]
  simp_rw [lintegral_eq_lintegral_meas_le _ (Eventually.of_forall hp) hf.aemeasurable]
  have heq : ∀ᶠ i in atTop,
      (∫⁻ t : ℝ in Ioi 0, (a i).restrict L {x | t ≤ f x}) =
        ∫⁻ t in Ioi 0, q i t := by
    filter_upwards [hC] with i hi
    congr 1
    funext t
    simp only [q, Measure.restrict_apply' hL.measurableSet]
    exact (min_eq_left ((measure_mono (inter_subset_right (s := {x | t ≤ f x}))).trans hi)
      (α := ℝ≥0∞)) |>.symm
  rw [limsup_congr heq]
  refine (limsup_lintegral_le W he hW hw).trans (lintegral_mono ?_)
  intro t
  simp only [q,Measure.restrict_apply' hL.measurableSet]
  exact (limsup_le_limsup (Eventually.of_forall fun _ => min_le_left _ C)).trans
    (h.1 _ (hL.inter_left (isClosed_le continuous_const hf)))


omit [MetricSpace X] [BorelSpace X] in
private theorem shift {g : X → ℝ} {ε : ℝ} {C : ℝ≥0∞}
    (hs : MeasurableSet L) (h : ∀ x ∈ L, f x ≤ g x + ε) (hc : μ L ≤ C) :
    (∫⁻ x in L, ENNReal.ofReal (f x) ∂μ) ≤
      (∫⁻ x in L, ENNReal.ofReal (g x) ∂μ) + ENNReal.ofReal ε * C := by
  refine le_trans (setLIntegral_mono' (g := fun x => ENNReal.ofReal (g x) + ENNReal.ofReal ε)
    hs (fun x hx => (ENNReal.ofReal_le_ofReal (h x hx)).trans ENNReal.ofReal_add_le)) ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  exact add_le_add_right (mul_le_mul_right hc _) _

/-- Smooth tests may vary with the regularization parameter. The error
of uniform approximation is controlled by the local mass bound. -/
theorem compare (ha : LocalWeak a μ) (hb : LocalWeak b ν)
    (hL : IsCompact L) (hm : μ L ≠ ∞) (hn : ν L ≠ ∞)
    (hf : Continuous f) (hp : 0 ≤ f) {g : ℕ → X → ℝ}
    (hg : TendstoUniformlyOn g f atTop L)
    (h : ∀ᶠ i in atTop, (∫⁻ x in L, ENNReal.ofReal (g i x) ∂b i) ≤
      ∫⁻ x in L, ENNReal.ofReal (g i x) ∂a i) :
    (∫⁻ x in interior L, ENNReal.ofReal (f x) ∂ν) ≤ ∫⁻ x in L, ENNReal.ofReal (f x) ∂μ := by
  obtain ⟨A,hA,hA'⟩ := bound ha hL hm
  obtain ⟨B,hB,hB'⟩ := bound hb hL hn
  have he : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds)
  have ht := ((ENNReal.Tendsto.mul_const he (Or.inr hA)).add
    (ENNReal.Tendsto.mul_const he (Or.inr hB))).const_add
      (∫⁻ x in L, ENNReal.ofReal (f x) ∂μ)
  simp only [zero_mul, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let c := ENNReal.ofReal ε * A + ENNReal.ofReal ε * B
  let z := fun i => ∫⁻ x in L, ENNReal.ofReal (f x) ∂a i
  have hmon : Monotone (fun t => t + c) := fun _ _ ht => add_le_add_left ht _
  refine (lower hb hf hp isOpen_interior).trans (le_trans liminf_le_limsup ?_)
  refine le_trans (b := limsup ((fun t => t + c) ∘ z) atTop) (limsup_le_limsup ?_) ?_
  · filter_upwards [h,hA',hB',Metric.tendstoUniformlyOn_iff.mp hg ε hε] with i hi ai bi gi
    have eg : ∀ x ∈ L, f x ≤ g i x + ε ∧ g i x ≤ f x + ε := by
      intro x hx
      have he := gi x hx
      rw [Real.dist_eq,abs_lt] at he
      constructor <;> linarith
    refine (lintegral_mono_set interior_subset).trans
      ((shift hL.measurableSet (fun x hx => (eg x hx).1) bi).trans ?_)
    change _ ≤ z i + c
    unfold c
    rw [← add_assoc]
    exact add_le_add_left (hi.trans (shift hL.measurableSet (fun x hx => (eg x hx).2) ai)) _
  · rw [← hmon.map_limsup_of_continuousAt z (continuous_id.add continuous_const).continuousAt]
    exact hmon (upper ha hf hp hL hm)



variable [LocallyCompactSpace X] [SecondCountableTopology X]
    {K U : Set X}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private theorem finite_density (hm : Radon μ) (hf : Continuous f) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  let _ := hm.1
  constructor
  intro S hS
  obtain ⟨C,hC⟩ := (hS.image hf).bddAbove
  rw [withDensity_apply _ hS.measurableSet]
  refine lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal C)
    measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem f hx)))) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

omit [SecondCountableTopology X] [BorelSpace X] in
theorem mass_le (ha : LocalWeak a μ) (hb : LocalWeak b ν) (hm : Radon μ)
    (hK : IsCompact K)
    (h : ∀ L, IsCompact L → K ⊆ interior L → ∀ᶠ i in atTop, b i L ≤ a i L) :
    ν K ≤ μ K := by
  let _ := hm.2.2
  rw [K.measure_eq_iInf_isOpen μ]
  refine le_iInf fun V => le_iInf fun hKV => le_iInf fun hV => ?_
  obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK hV hKV
  calc
    ν K ≤ ν (interior L) := measure_mono hin
    _ ≤ liminf (fun i => b i (interior L)) atTop := hb.2 _ isOpen_interior
    _ ≤ limsup (fun i => b i (interior L)) atTop := liminf_le_limsup
    _ ≤ limsup (fun i => a i L) atTop := limsup_le_limsup <|
      (h L hL hin).mono fun _ hi => (measure_mono interior_subset).trans hi
    _ ≤ μ L := ha.1 L hL
    _ ≤ μ V := measure_mono hout

/-- Shrink the neighborhood after passage to the limit. No assumption is
needed about the two limiting measures of the boundary of K. -/
theorem compact_compare (ha : LocalWeak a μ) (hb : LocalWeak b ν) (hm : Radon μ)
    (hn : Radon ν) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Continuous f) (hp : 0 ≤ f) {g : ℕ → X → ℝ}
    (hg : ∀ L, IsCompact L → L ⊆ U → TendstoUniformlyOn g f atTop L)
    (h : ∀ L, IsCompact L → K ⊆ interior L → L ⊆ U →
      ∀ᶠ i in atTop, (∫⁻ x in L, ENNReal.ofReal (g i x) ∂b i) ≤
        ∫⁻ x in L, ENNReal.ofReal (g i x) ∂a i) :
    (∫⁻ x in K, ENNReal.ofReal (f x) ∂ν) ≤ ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ := by
  let _ := hm.1
  let _ := hn.1
  let _ := finite_density hm hf
  let w : X → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  rw [← withDensity_apply (μ := μ) _ hK.measurableSet,K.measure_eq_iInf_isOpen (μ.withDensity w)]
  refine le_iInf fun V => le_iInf fun hKV => le_iInf fun hV => ?_
  obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK (hV.inter hU) (subset_inter hKV hKU)
  have hLU : L ⊆ U := hout.trans inter_subset_right
  rw [withDensity_apply _ hV.measurableSet]
  exact (lintegral_mono_set hin).trans ((compare ha hb hL hL.measure_lt_top.ne
    hL.measure_lt_top.ne hf hp (hg L hL hLU) (h L hL hin hLU)).trans
      (lintegral_mono_set (hout.trans inter_subset_left)))

end Weak


open SmoothIBP
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

/-- A common smoothing operator for the functions and the test. On any
fixed patch, its outputs are eventually admissible and preserve order.
Agreement off a compact set persists outside any larger neighborhood. -/
structure Smoothing (k : ℕ) (Ω : Set (Point n)) where
  reg : FieldOn Ω → ℕ → Point n → ℝ
  smooth : ∀ {f μ}, HasHessian k f μ → ∀ i, ContDiff ℝ 3 (reg f i)
  approx : ∀ {f μ}, HasHessian k f μ → Approximates k f (reg f)
  uniform : ∀ {f : Ω → ℝ} {μ}, Continuous f → HasHessian k (liftField f) μ →
    ∀ L : Set Ω, IsCompact L →
    TendstoUniformlyOn (fun i x => reg (liftField f) i x.val) f atTop L
  ordered : ∀ {a b μ ν}, HasHessian k a μ → HasHessian k b ν → a ≤ b →
    ∀ L : Set Ω, IsCompact L → ∀ᶠ i in atTop,
      ∀ x ∈ Subtype.val '' L, reg a i x ≤ reg b i x
  support : ∀ {a b μ ν}, HasHessian k a μ → HasHessian k b ν → ∀ K : Set Ω, IsCompact K →
    (∀ x ∉ K, a x = b x) → ∀ L : Set Ω, IsCompact L → K ⊆ interior L →
    ∀ᶠ i in atTop, ∀ x ∉ Subtype.val '' L, reg b i x = reg a i x

/-- Smooth coefficient identities proved in SmoothIBPPath. They involve only
pointwise matrix calculus, with no statement about measures or integrals. -/
def Linearization (n k : ℕ) : Prop :=
  ∀ (K : Set (Point n)) (a b : Point n → ℝ), IsCompact K →
    ContDiff ℝ 3 a → ContDiff ℝ 3 b →
    (∀ x ∈ K, closedCone k (hessian a x)) → (∀ x ∈ K, closedCone k (hessian b x)) →
    (∀ x ∉ K, b x = a x) → ∃ P : Pair k K a b,
      ∀ ψ : Point n → ℝ, ContDiff ℝ 2 ψ → (∀ x ∈ K, closedCone k (hessian ψ x)) →
      ∀ x ∈ K, 0 ≤ lin P.A ψ x

variable (S : Smoothing k Ω) (N : Linearization n k) (hΩ : IsOpen Ω)
  (G : ∀ {u}, Phi k u → HasHessian k u (M u))
  {a b : FieldOn Ω} {μa μb μψ : Measure Ω} {K : Set Ω}

theorem Smoothing.cone (h : HasHessian k a μa) (hL : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ Subtype.val '' K, closedCone k (hessian (S.reg a i) x) := by
  filter_upwards [(S.approx h).2 K hL] with i hi
  rintro x ⟨y, hy, rfl⟩
  exact (hi _ hy).2

include N in
theorem pairs (ha : HasHessian k a μa) (hb : HasHessian k b μb) (hk : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) (L : Set Ω) (hl : IsCompact L) (hin : K ⊆ interior L) :
    ∀ᶠ i in atTop, ∃ P : Pair k (Subtype.val '' L) (S.reg a i) (S.reg b i),
      ∀ ψ : Point n → ℝ, ContDiff ℝ 2 ψ →
      (∀ x ∈ Subtype.val '' L, closedCone k (hessian ψ x)) →
      ∀ x ∈ Subtype.val '' L, 0 ≤ lin P.A ψ x := by
  filter_upwards [S.cone ha hl, S.cone hb hl, S.support ha hb K hk he L hl hin]
    with i ca cb h
  exact N _ _ _ (hl.image continuous_subtype_val) (S.smooth ha i) (S.smooth hb i) ca cb h

include S N hΩ in
/-- Equation (2.3) in the compact-set form of LocalLaws.balance. -/
theorem balance (ha : HasHessian k a μa) (hb : HasHessian k b μb) (K : Set Ω) (hk : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) : μa K = μb K := by
  let _ := hΩ.locallyCompactSpace
  have hw := ha.weak _ (S.approx ha)
  have hv := hb.weak _ (S.approx hb)
  have h (L : Set Ω) (hl : IsCompact L) (hin : K ⊆ interior L) :
      ∀ᶠ i in atTop, (smoothMeasure k Ω (S.reg a i)) L = (smoothMeasure k Ω (S.reg b i)) L := by
    filter_upwards [pairs S N ha hb hk he L hl hin] with i hi
    obtain ⟨P,_⟩ := hi
    exact P.mass hΩ hl
  exact le_antisymm
    (mass_le hv hw hb.radon hk fun L hl hin => (h L hl hin).mono fun _ e => e.le)
    (mass_le hw hv ha.radon hk fun L hl hin => (h L hl hin).mono fun _ e => e.ge)


private theorem hessian_sub (f : Point n → ℝ) (C : ℝ) :
    hessian (fun x => f x - C) = hessian f := by
  have e : fderiv ℝ (fun x => f x - C) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
  unfold hessian
  rw [e]

include S N hΩ in
/-- The nonnegative weight C − ψ on a neighborhood of the compact set.
The additive constant plays no role in the mixed Hessian. -/
theorem shifted_order (ha : HasHessian k a μa) (hb : HasHessian k b μb) (hab : a ≤ b)
    (hk : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : HasHessian k (liftField ψ) μψ)
    {C : ℝ} (hC : ∀ x ∈ K, ψ x < C - 1) :
    (∫⁻ x in K, ENNReal.ofReal (C - ψ x) ∂μb) ≤
      ∫⁻ x in K, ENNReal.ofReal (C - ψ x) ∂μa := by
  let _ := hΩ.locallyCompactSpace
  let U := {x | ψ x < C - 1}
  let f := fun x => max (C - ψ x) 0
  let v := S.reg (liftField ψ)
  let g := fun i (x : Ω) => -(v i x.val - C)
  have hi {μ : Measure Ω} :
      (∫⁻ x in K, ENNReal.ofReal (C - ψ x) ∂μ) = ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ := by
    apply setLIntegral_congr_fun hk.measurableSet
    intro x hx
    dsimp only [f]
    rw [max_eq_left (by linarith [hC x hx] : 0 ≤ C - ψ x)]
  rw [hi, hi]
  refine compact_compare (ha.weak _ (S.approx ha)) (hb.weak _ (S.approx hb))
    ha.radon hb.radon hk (U := U) (isOpen_lt hc continuous_const)
    (fun x hx => hC x hx) (continuous_const.sub hc |>.max continuous_const)
    (fun _ => le_max_right _ _) (g := g) ?_ ?_
  · intro L hl hLU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (S.uniform hc ht L hl) ε hε] with i hi
    intro x hx
    have hc' : ψ x < C - 1 := hLU hx
    change dist (max (C - ψ x) 0) (-(v i x.val - C)) < ε
    rw [max_eq_left (by linarith : 0 ≤ C - ψ x), neg_sub, dist_sub_left]
    exact hi x hx
  · intro L hl hKL hLU
    filter_upwards [pairs S N ha hb hk he L hl hKL,S.ordered ha hb hab L hl,
      S.cone ht hl,Metric.tendstoUniformlyOn_iff.mp (S.uniform hc ht L hl) 1 one_pos]
      with i hi hle hcone hdist
    obtain ⟨P,hP⟩ := hi
    have cs : ContDiff ℝ 2 (fun x => v i x - C) :=
      ((S.smooth ht i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).sub contDiff_const
    apply P.weighted hΩ hl (ψ := fun x => v i x - C)
    refine ⟨hle,cs,?_,hP _ cs ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      have h1 : ψ x < C - 1 := hLU hx
      have h2 : dist (ψ x) (v i x.val) < 1 := hdist x hx
      rw [Real.dist_eq,abs_lt] at h2
      linarith
    · rw [hessian_sub]
      exact hcone

include S N hΩ in
/-- Equation (2.4), valid for arbitrary continuous admissible tests.
No sign or global boundedness restriction is imposed on the test. -/
theorem weighted (ha : HasHessian k a μa) (hb : HasHessian k b μb) (hab : a ≤ b)
    (hk : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : HasHessian k (liftField ψ) μψ) :
    (∫ x in K, ψ x ∂μa) ≤ ∫ x in K, ψ x ∂μb := by
  let _ := ha.radon.1
  let _ := hb.radon.1
  obtain ⟨D,hD⟩ := (hk.image hc).bddAbove
  let C := D + 2
  have hC (x) (hx : x ∈ K) : ψ x < C - 1 := by
    have hd : ψ x ≤ D := hD (mem_image_of_mem ψ hx)
    unfold C
    linarith
  have hs := shifted_order S N hΩ ha hb hab hk he hc ht hC
  have aux (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] :
      (∫⁻ x in K, ENNReal.ofReal (C - ψ x) ∂μ).toReal =
      μ.real K • C - ∫ x in K, ψ x ∂μ := by
    have hi : 0 ≤ᵐ[μ.restrict K] (fun x => C - ψ x) := by
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      change 0 ≤ C - ψ x
      linarith [hC x hx]
    rw [← integral_eq_lintegral_of_nonneg_ae hi (continuous_const.sub hc).aestronglyMeasurable,
      integral_sub (continuous_const.continuousOn.integrableOn_compact hk)
        (hc.continuousOn.integrableOn_compact hk), setIntegral_const]
  have hfin : (∫⁻ x in K, ENNReal.ofReal (C - ψ x) ∂μa) ≠ ∞ := by
    let _ := finite_density ha.radon ((continuous_const (y := C)).sub hc)
    rw [← withDensity_apply _ hk.measurableSet]
    exact hk.measure_lt_top.ne
  have h := ENNReal.toReal_mono hfin hs
  rw [aux,aux,Measure.real,Measure.real,balance S N hΩ ha hb K hk he] at h
  linarith


include S N hΩ G in
/-- The exact global inequality used by the boundary-class argument.
Use compact exhaustion only for the nonnegative integrals. -/
theorem weightedOrder : Boundary.WeightedOrder k Ω M := by
  let _ := hΩ.locallyCompactSpace
  rintro a b ha hb hab ⟨K,hk,he⟩ ψ hc ht
  let _ := (G ha.1).radon.1
  let _ := (G hb.1).radon.1
  let w := fun x => ENNReal.ofReal (-ψ x)
  let _ := finite_density (G hb.1).radon hc.neg
  have hi (L : Set Ω) (hL : IsCompact L) (hKL : K ⊆ L) :
      (∫⁻ x in L, w x ∂M b) ≤ ∫⁻ x in L, w x ∂M a := by
    have hw := weighted S N hΩ (G ha.1) (G hb.1) hab hL
      (fun x hx => he x (fun hx' => hx (hKL hx'))) hc (G ht.1)
    have aux (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] :
        (∫⁻ x in L, w x ∂μ) = ENNReal.ofReal (-(∫ x in L, ψ x ∂μ)) := by
      have hn : 0 ≤ᵐ[μ.restrict L] (fun x => -ψ x) :=
        Eventually.of_forall fun x => neg_nonneg.mpr (ht.2 x).2
      unfold w
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => - ψ x) (hc.neg.continuousOn.integrableOn_compact hL) hn,
        integral_neg]
    rw [aux, aux]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg hw)
  change (∫⁻ x, w x ∂M b) ≤ ∫⁻ x, w x ∂M a
  rw [← Measure.restrict_univ (μ := M b), ← withDensity_apply (μ := M b) w MeasurableSet.univ,
    MeasurableSet.univ.measure_eq_iSup_isCompact ((M b).withDensity w)]
  refine iSup_le fun L => iSup_le fun _ => iSup_le fun hl => ?_
  rw [withDensity_apply _ hl.measurableSet]
  refine (lintegral_mono_set (subset_union_right (s := K))).trans
    ((hi (K ∪ L) (hk.union hl) subset_union_left).trans ?_)
  exact lintegral_mono_set (subset_univ _) |>.trans_eq (by rw [Measure.restrict_univ])


include S N hΩ G in
/-- Replaces both the balance and the weighted-order hypotheses in the
manuscript interface. All other inputs to that interface are unchanged. -/
theorem laws
    (locality : Locality.Background k Ω M)
    (continuity : ∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
      LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u))
    (reps : ∀ {u v}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v)
    (addition : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
      ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
      M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)) :
    Manuscript.LocalLaws k Ω M ∧ Boundary.WeightedOrder k Ω M :=
  ⟨⟨locality,G,continuity,reps,addition,
      fun ha hb => balance S N hΩ (G ha) (G hb)⟩,weightedOrder S N hΩ G⟩

end Hessian.IntegrationLimit
