import Hessian.TW2Energy
import Hessian.TW2WeakLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Local L¹ convergence and smooth approximations on exhausting sets -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported
namespace TW2

variable {n k : ℕ} {Ω : Domain n}

instance localCompactDomain (Ω : Domain n) : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace

def dx (Ω : Domain n) : Measure Ω := volume.comap (Subtype.val : Ω → Space n)

instance finite_dx (Ω : Domain n) : IsFiniteMeasureOnCompacts (dx Ω) where
  lt_top_of_isCompact := by
    intro K hK
    exact lt_of_eq_of_lt ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).comap_apply volume K) ((hK.image continuous_subtype_val).measure_lt_top)

def exhaustion (Ω : Domain n) := CompactExhaustion.choice Ω

def region (Ω : Domain n) (j : ℕ) : Set (Space n) := Subtype.val '' (exhaustion Ω j)

lemma region_compact (Ω : Domain n) (j) : IsCompact (region Ω j) :=
  ((exhaustion Ω).isCompact j).image continuous_subtype_val

lemma region_inside (Ω : Domain n) (j) : region Ω j ⊆ Ω :=
  fun _ ⟨x,_,he⟩ => he ▸ x.property

lemma region_mono (Ω : Domain n) {i j} (h : i ≤ j) : region Ω i ⊆ region Ω j :=
  image_mono ((exhaustion Ω).subset h)

structure Potential (Ω : Domain n) (k : ℕ) where
  val : Space n → EReal
  adm : KConvex k Ω val
  proper : ProperAE volume Ω val
  loc : LocallyIntegrableOn (fun x => (val x).toReal) Ω volume

def Potential.real (u : Potential Ω k) : FieldFn n := fun x => (u.val x).toReal

/-- No demand for a globally smooth extension from a relatively compact set. -/
structure Patch (Ω : Domain n) (k : ℕ) where
  level : ℕ
  f : FieldFn n
  W : Set (Space n)
  openW : IsOpen W
  covers : region Ω level ⊆ W
  inside : W ⊆ Ω
  smooth : SmoothK k W f

lemma Patch.int (p : Patch Ω k) {j} (hj : j ≤ p.level) :
    IntegrableOn p.f (region Ω j) volume :=
  (p.smooth.1.continuousOn.mono ((region_mono Ω hj).trans p.covers)).integrableOn_compact
    (region_compact Ω j)

lemma Potential.int (u : Potential Ω k) (j) : IntegrableOn u.real (region Ω j) volume :=
  u.loc.integrableOn_compact_subset (region_inside Ω j) (region_compact Ω j)

def gap (Ω : Domain n) (j : ℕ) (v w : FieldFn n) :=
  ∫ x in region Ω j, |v x - w x|

lemma gap_nonneg (Ω : Domain n) (j) (v w : FieldFn n) : 0 ≤ gap Ω j v w :=
  integral_nonneg fun _ => abs_nonneg _

lemma gap_tri {j : ℕ} {v w z : FieldFn n}
    (hv : IntegrableOn v (region Ω j) volume) (hw : IntegrableOn w (region Ω j) volume)
    (hz : IntegrableOn z (region Ω j) volume) :
    gap Ω j v z ≤ gap Ω j v w + gap Ω j w z := by
  refine le_trans ?_ (integral_add (hv.sub hw).abs (hw.sub hz).abs).le
  exact integral_mono (hv.sub hz).abs ((hv.sub hw).abs.add (hw.sub hz).abs)
    (fun x => abs_sub_le (v x) (w x) (z x))

def LocalL1 (Ω : Domain n) (v : ℕ → FieldFn n) (w : FieldFn n) :=
  ∀ j, Tendsto (fun i => gap Ω j (v i) w) atTop (𝓝 0)

def InMeasure (u : ℕ → Potential Ω k) (w : Potential Ω k) :=
  ∀ K : Set (Space n), IsCompact K → K ⊆ Ω →
    TendstoInMeasure (volume.restrict K) (fun i => (u i).real) atTop w.real

structure Approaches (p : ℕ → Patch Ω k) (u : Potential Ω k) : Prop where
  grows : Tendsto (fun i => (p i).level) atTop atTop
  l1 : LocalL1 Ω (fun i => (p i).f) u.real

lemma Patch.test_int (p : Patch Ω k) (φ : C_c(Ω, ℝ)) :
    IntegrableOn (fun x : Ω => φ x * F k p.f x) (exhaustion Ω p.level) (dx Ω) := by
  have hc : ContinuousOn (fun x : Ω => F k p.f x) (exhaustion Ω p.level) :=
    (continuous_F p.openW p.smooth.1 k).comp continuous_subtype_val.continuousOn
      (fun x hx => p.covers ⟨x,hx,rfl⟩)
  exact (φ.continuous.continuousOn.mul hc).integrableOn_compact ((exhaustion Ω).isCompact _)

/-- The measure tested on a patch is the actual integral of (1.3). -/
def Patch.action (p : Patch Ω k) (hk : 1 ≤ k) : Action Ω :=
  PositiveLinearMap.mk₀
    { toFun := fun φ => ∫ x in exhaustion Ω p.level, φ x * F k p.f x ∂dx Ω
      map_add' := by
        intro φ ψ
        simp only [CompactlySupportedContinuousMap.add_apply, add_mul]
        exact integral_add (p.test_int φ) (p.test_int ψ)
      map_smul' := by
        intro c φ
        simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul, RingHom.id_apply] }
    (by
      intro φ hφ
      apply setIntegral_nonneg ((exhaustion Ω).isCompact _).measurableSet
      intro x hx
      exact mul_nonneg (hφ x) ((p.smooth.2 _ (p.covers ⟨x,hx,rfl⟩)).2 k hk le_rfl))

end TW2
