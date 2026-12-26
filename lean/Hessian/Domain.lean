import Hessian.RegZoom
import Hessian.SpaceMix
import Hessian.Conditional
import Hessian.Entire
import Hessian.Extension
import Hessian.Transport
import Hessian.Restriction
import Hessian.Compose

/-! The local argument on the original domain. Only the coordinate
identification of a single Hessian graph is required. The pair of fields,
the auxiliary function and the countable family of maxima are built below. -/
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace Hessian.Domain
open Conditional Zoom Rescaling Tangent Extension
variable {n k : ℕ} {Ω : Set (Point n)} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Classical inputs in the Euclidean model. -/
structure Inputs (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  A : (Space ι → ℝ) → Prop
  P : (Space ι → ℝ) → Set (Space ι)
  H : (Space ι → ℝ) → Measure (Space ι)
  G : Space ι → ℝ → (Space ι → ℝ) → Measure (Space ι) → Prop
  limit : Zoom.Theory volume k A H G
  liouville : Zoom.OnUnit volume H A
  entire : Locality.EntireInputs volume A H P (Reg.admissible k) (Reg.spaceMeasure k)

variable (I : Inputs ι k) (hk : 2 ≤ k)

theorem Inputs.range (I : Inputs ι k) : 2*k ≤ Fintype.card (Unit ⊕ ι) := by
  simpa using I.limit.range

theorem Inputs.mixed (I : Inputs ι k) :
    Chain.MixedPositivity (Fintype.card (Unit ⊕ ι)) k :=
  ConeAddition.mixed (by have h := I.range; omega)

include hk in
theorem Inputs.rigidity : Zoom.Rigidity volume I.A I.H I.P :=
  Reg.rigidity I.entire (by omega) (by have h := I.range; omega)

include I hk in
/-- The pointwise conclusion for the upper semicontinuous representatives. -/
theorem Inputs.proportional {f g : Space ι → ℝ}
    (hf : I.A f) (hg : I.A g) (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ᵐ x ∂volume, f x < 0) (ng : ∀ᵐ x ∂volume, g x < 0)
    (hc : I.H (mix f g) (I.P f ∪ I.P g)ᶜ = 0)
    {u v : FieldOn (Space ι)} (hu : Reg.admissible k u) (hv : Reg.admissible k v)
    (hw : ∀ᵐ x ∂volume, u x = (f x : EReal)) (hz : ∀ᵐ x ∂volume, v x = (g x : EReal)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c:EReal) * v x :=
  I.entire.pointwise hu hv hw hz (I.rigidity hk hf hg mf mg nf ng hc)

/-- Compatibility of the two descriptions of a single Hessian measure.
An extension only has to represent the field on the chosen compact set. -/
def Compatible (k : ℕ) (e : Ω → Space ι)
    (G : Space ι → ℝ → (Space ι → ℝ) → Measure (Space ι) → Prop) : Prop :=
  ∀ {u : FieldOn Ω} {τ : Measure Ω}, HasHessian k u τ → ∀ {R : Set Ω}, IsCompact R →
    ∀ {f : Space ι → ℝ}, (∀ᵐ x ∂(dx Ω).restrict R, (f (e x) : EReal) = u x) →
    ∀ {y r}, 0 < r → ball y r ⊆ e '' interior R → G y r f ((τ.restrict R).map e)

structure Chart (I : Inputs ι k) (Ω : Set (Point n)) where
  dim : Fintype.card (Unit ⊕ ι) = n
  e : Ω → Space ι
  embedding : IsOpenEmbedding e
  vol : (dx Ω).map e = volume.restrict (range e)
  global : Compatible k e I.G
  localGraph : ∀ Q : Set Ω, Compatible k (e ∘ Restriction.inc Q) I.G

variable {I} (J : Chart I Ω) {M : FieldOn Ω → Measure Ω} (C : Calculus k Ω M)
    {u v : FieldOn Ω} (hu : Phi k u) (hv : Phi k v) (hΩ : IsOpen Ω)
    {R Q S : Set Ω} (hR : IsCompact R) (hRQ : R ⊆ interior Q)
    (hneg : ∀ x ∈ Q, u x < 0 ∧ v x < 0)

def push (e : Ω → Space ι) (R : Set Ω) (μ : Measure Ω) := (μ.restrict R).map e

omit [DecidableEq ι] in
theorem push_finite (e : Ω → Space ι) (hR : IsCompact R)
    (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasure (push e R μ) := by
  let _ : IsFiniteMeasure (μ.restrict R) := isFiniteMeasure_restrict.mpr hR.measure_lt_top.ne
  unfold push
  infer_instance

include J C hu hR in
theorem real_rep :
    ∀ᵐ x ∂(dx Ω).restrict R, (real J.e R u (J.e x) : EReal) = u x := by
  filter_upwards [ae_restrict_mem hR.measurableSet,
    ae_restrict_of_ae (C.graph hu).finiteAE] with x hx hf
  rw [real_image J.embedding hx, EReal.coe_toReal (hu.noTop x) hf]

include J C hu hv hR in
theorem max_rep (i : ℕ) :
    ∀ᵐ x ∂(dx Ω).restrict R,
      (maxAt (real J.e R u) (real J.e R v) i (J.e x) : EReal) = (u ⊔ multiplied v i) x := by
  filter_upwards [real_rep J C hu hR, real_rep J C hv hR] with x hx hy
  simp only [maxAt,Pi.sup_apply,multiplied,← hx,← hy,← EReal.coe_mul]
  rcases le_total (real J.e R u (J.e x)) (multiplier i * real J.e R v (J.e x)) with h|h
  · rw [max_eq_right h,sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h,sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h)]

include J hu hv hΩ hR hRQ hneg hk in
theorem mix_graph :
    ∃ ξ : Measure (Space ι), IsFiniteMeasure ξ ∧
      ∀ {y r}, 0 < r → ball y r ⊆ J.e '' interior R →
        I.G y r (mix (real J.e R u) (real J.e R v)) ξ := by
  let j := Restriction.inc Q
  have hj : IsOpenEmbedding j := Restriction.embedding hΩ Q
  have hjr : range j = interior Q := Restriction.range_inc Q
  have hjQ (x) : j x ∈ Q := interior_subset (hjr ▸ (mem_range_self x : j x ∈ range j))
  have hpre : j '' (j ⁻¹' R) = R :=
    image_preimage_eq_of_subset (hjr.symm ▸ hRQ)
  have hc : IsCompact (j ⁻¹' R) := hj.isEmbedding.isCompact_iff.mpr (hpre.symm ▸ hR)
  have hkn : k ≤ n := by have h := I.range; have hd := J.dim; omega
  obtain ⟨hw,he⟩ := Reg.composite_graph (by omega) hkn (Restriction.isOpen hΩ Q)
    (Restriction.admissible hΩ Q hu) (Restriction.admissible hΩ Q hv)
    (fun x => (hneg _ (hjQ x)).1) (fun x => (hneg _ (hjQ x)).2)
  let _ := hw.radon.1
  refine ⟨_,push_finite (J.e ∘ j) hc (hessianMeasure k (Reg.composite (u ∘ j) (v ∘ j))),fun {y r} hr hs =>
    J.localGraph Q hw hc ?_ hr ?_⟩
  · filter_upwards [ae_restrict_mem hc.measurableSet, ae_restrict_of_ae he] with x hx heq
    have hm : j x ∈ R := hx
    simp only [mix,Function.comp_apply] at heq ⊢
    change (mix (real J.e R u) (real J.e R v) (J.e (j x)) : EReal) = _
    simp only [mix,real_image J.embedding hm]
    exact heq.symm
  · rintro z hz
    obtain ⟨x,hx,rfl⟩ := hs hz
    obtain ⟨b,rfl⟩ := (show x ∈ range j from hjr.symm ▸ hRQ (interior_subset hx))
    exact ⟨b,preimage_interior_subset_interior_preimage hj.continuous hx,rfl⟩


include J C hu hv hΩ hR hRQ hneg hk in
theorem patch (hS : S ⊆ interior R) (hp : S ⊆ poles u v) :
    ∃ ξ : Measure (Space ι), IsFiniteMeasure ξ ∧
      Patch volume I.G (real J.e R u) (real J.e R v)
        (push J.e R (M u)) (push J.e R (M v)) ξ
        (fun i => push J.e R (M (u ⊔ multiplied v i))) (J.e '' S) := by
  obtain ⟨ξ,hfin,hξ⟩ := mix_graph hk J hu hv hΩ hR hRQ hneg
  have hn (x) (hx : x ∈ R) := hneg x (interior_subset (hRQ hx))
  refine ⟨ξ,hfin,measurable J.embedding hR hu.upper.measurable,
    measurable J.embedding hR hv.upper.measurable,
    Extension.locallyIntegrable J.embedding J.vol hR ((C.graph hu).integrable R hR),
    Extension.locallyIntegrable J.embedding J.vol hR ((C.graph hv).integrable R hR),
    nonpos J.embedding (fun x hx => (hn x hx).1.le),
    nonpos J.embedding (fun x hx => (hn x hx).2.le),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (J.embedding.isOpenMap _ (isOpen_interior (s := R)))
    (J.e x) (mem_image_of_mem _ (hS hx))
  exact ⟨r,hr,J.global (C.graph hu) hR (real_rep J C hu hR) hr hs,
    J.global (C.graph hv) hR (real_rep J C hv hR) hr hs,hξ hr hs,
    fun i => J.global (C.graph (hu.maximum (hv.positive_multiple (multiplier_range i).1)))
      hR (max_rep J C hu hv hR i) hr hs,
    Extension.pole J.embedding J.vol (hS hx) (hu.upper x) (hp hx).1
      (C.graph hu).finiteAE hu.noTop r⟩

/-- The three alternatives for the original Radon–Nikodym derivatives. -/
def Alternatives (k : ℕ) (M : FieldOn Ω → Measure Ω) (u v : FieldOn Ω)
    (ν : Measure Ω) (x : Ω) : Prop :=
  1 ≤ density (M u) ν x ∧ 1 ≤ density (M v) ν x ∧
    TangentData k multiplier (fun i => density (M (u ⊔ multiplied v i)) ν x)
      (density (M u) ν x) (density (M v) ν x)

variable {ν : Measure Ω} (a : ν ≤ M u) (b : ν ≤ M v)

include J C hu hv hΩ hR hRQ hneg hk a b in
theorem on_patch (hS : S ⊆ interior R) (hp : S ⊆ poles u v) (meas : MeasurableSet S) :
    ∀ᵐ x ∂ν.restrict S, Alternatives k M u v ν x := by
  let _ := hΩ.locallyCompactSpace
  let _ := (C.graph hu).radon.1
  let _ := (C.graph hv).radon.1
  let _ : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hK => (Measure.le_iff'.mp a _).trans_lt hK.measure_lt_top⟩
  let ρ := fun i => M (u ⊔ multiplied v i)
  let _ : ∀ i, IsFiniteMeasureOnCompacts (ρ i) :=
    fun i => (C.graph (hu.maximum (hv.positive_multiple (multiplier_range i).1))).radon.1
  let _ := push_finite J.e hR ν
  let _ := push_finite J.e hR (M u)
  let _ := push_finite J.e hR (M v)
  let _ : ∀ i, IsFiniteMeasure (push J.e R (ρ i)) := fun i => push_finite J.e hR (ρ i)
  obtain ⟨ξ,hfin,pp⟩ := patch hk J C hu hv hΩ hR hRQ hneg hS hp
  let _ := hfin
  have he := J.embedding.measurableEmbedding
  have ha : push J.e R ν ≤ push J.e R (M u) :=
    Measure.map_mono (Measure.restrict_mono_measure a R) he.measurable
  have hb : push J.e R ν ≤ push J.e R (M v) :=
    Measure.map_mono (Measure.restrict_mono_measure b R) he.measurable
  have hd := Zoom.ae_data I.limit I.liouville
    I.entire.toEntire (I.rigidity hk) pp (he.measurableSet_image' meas) ha hb
  have hSR := hS.trans interior_subset
  have hmap : (push J.e R ν).restrict (J.e '' S) = (ν.restrict S).map J.e := by
    rw [push, Measure.restrict_map he.measurable (he.measurableSet_image' meas),
      he.injective.preimage_image,Measure.restrict_restrict_of_subset hSR]
  rw [hmap] at hd
  have hle := ae_mono (Measure.restrict_mono_set ν hSR)
  have eq (τ : Measure Ω) [IsFiniteMeasureOnCompacts τ] :
      ∀ᵐ x ∂ν.restrict S, density (push J.e R τ) (push J.e R ν) (J.e x) = density τ ν x :=
    (Transport.density_map he hR.measurableSet τ ν).filter_mono hle
  have hall := ae_all_iff.mpr (fun i => eq (ρ i))
  filter_upwards [he.ae_map_iff.mp hd,eq (M u),eq (M v),hall] with x hx h1 h2 h3
  have hh : (fun i => density (push J.e R (ρ i)) (push J.e R ν) (J.e x)) =
      (fun i => density (ρ i) ν x) := funext h3
  unfold Alternatives
  rw [← h1,← h2]
  exact ⟨hx.1,hx.2.1,hh ▸ hx.2.2⟩


include J C hu hv hΩ hk a b in
/-- The negative neighborhoods of the common poles admit a countable
compact exhaustion. The Hessian measures need not be globally finite. -/
theorem alternatives :
    ∀ᵐ x ∂ν.restrict (poles u v), Alternatives k M u v ν x := by
  let _ := hΩ.locallyCompactSpace
  let U : Set Ω := {x | u x < 0 ∧ v x < 0}
  have hU : IsOpen U := (hu.upper.isOpen_preimage 0).inter (hv.upper.isOpen_preimage 0)
  have hsub : poles u v ⊆ U := by
    intro x hx
    exact ⟨(hx.1.trans_lt EReal.bot_lt_zero),(hx.2.trans_lt EReal.bot_lt_zero)⟩
  have hp : MeasurableSet (poles u v) :=
    (measurableSet_eq_fun hu.upper.measurable measurable_const).inter
      (measurableSet_eq_fun hv.upper.measurable measurable_const)
  let _ := hU.locallyCompactSpace
  have hc : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hcov⟩ := hc
  have hcov' : ⋃ j, poles u v ∩ K j = poles u v := by
    rw [← inter_iUnion,hcov,inter_eq_self_of_subset_left hsub]
  rw [← hcov', ae_restrict_iUnion_iff]
  intro j
  have hs : K j ⊆ U := hcov ▸ subset_iUnion K j
  obtain ⟨R,hR,hKR,hRU⟩ := exists_compact_between (hK j) hU hs
  obtain ⟨Q,_,hRQ,hQU⟩ := exists_compact_between hR hU hRU
  exact on_patch hk J C hu hv hΩ hR hRQ (fun _ hx => hQU hx) a b
    (inter_subset_right.trans hKR) inter_subset_left (hp.inter (hK j).measurableSet)

include J C hu hv hΩ hk a b in
/-- Equation (4.10) on Ω for the actual measures of the maxima. -/
theorem sharp :
    ∀ᵐ x ∂ν.restrict (poles u v), Set.Subsingleton
      {i | density (M (u ⊔ multiplied v i)) ν x <
        min (density (M u) ν x) (multiplier i ^ k * density (M v) ν x)} := by
  filter_upwards [alternatives hk J C hu hv hΩ a b] with x hx
  exact sharp_density multiplier_strict.injective hx.2.2

include J C hΩ hk in
theorem construct : PoleConstruction k Ω M := by
  intro u v ν hu hv a b
  let ρ := fun i => M (u ⊔ multiplied v i)
  refine ⟨dominated_regular hΩ C hu a, ⟨{
    t := multiplier, range := multiplier_range, converge := multiplier_limit
    ρ := ρ, upper := (multiplied_weak C hu hv).1
    f := fun i => density (ρ i) ν
    meas := fun i => ((ρ i).measurable_rnDeriv ν).ennreal_toReal
    density := fun i =>
      (withDensity_mono (Eventually.of_forall (fun _ => ENNReal.ofReal_toReal_le))).trans
        ((ρ i).withDensity_rnDeriv_le ν)
    tangent := ?_ }⟩⟩
  filter_upwards [alternatives hk J C hu hv hΩ a b] with x hx
  exact ⟨_,_,hx.1,hx.2.1,hx.2.2⟩

include J C hu hv hΩ hk a b in
/-- Theorem 1.2, without a tangent or proportionality hypothesis. -/
theorem maximum : ν ≤ M (u ⊔ v) :=
  Hessian.maximum C (construct hk J C hΩ) hu hv a b

include J C hΩ hk in
theorem uniqueness (Q : StrictTest k Ω M) {μ : Measure Ω}
    (h1 : HasHessian k u μ) (h2 : HasHessian k v μ)
    (zu : ZeroTrace u) (zv : ZeroTrace v) : u = v :=
  dirichlet_uniqueness hΩ C (construct hk J C hΩ) Q h1 h2 zu zv

include J C hΩ hk in
theorem boundary (B : BoundaryLaws k Ω M) (h1 : BoundaryClass k M u)
    (h2 : BoundaryClass k M v) (same : M u = M v) : u = v :=
  unique_boundary C (construct hk J C hΩ) B h1 h2 same

end Hessian.Domain
