import Hessian.Homogeneity
import Hessian.BoundaryApprox
import Hessian.BoundaryMass
import Hessian.Quadratic

/-! Lemma 5.1 and its use in comparison and truncation. The weighted
integration-by-parts inequality on compact perturbations is displayed
separately. No mass semicontinuity at the boundary is assumed. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Boundary
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
    {u v : FieldOn Ω}

/-- The weighted integration-by-parts inequality from Section 2.
Only bounded zero-trace functions and bounded continuous tests are used. -/
def WeightedOrder (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop :=
  ∀ {a b : FieldOn Ω}, BoundaryApprox.Valid k a → BoundaryApprox.Valid k b → a ≤ b →
    (∃ K, IsCompact K ∧ ∀ x ∉ K, a x = b x) →
    ∀ ψ : Ω → ℝ, Continuous ψ → ψ ∈ admissibleTests k Ω →
      (∫⁻ x, ENNReal.ofReal (-ψ x) ∂M b) ≤ ∫⁻ x, ENNReal.ofReal (-ψ x) ∂M a

theorem weight_test (N : Normalization k Ω M) {r : Ω → ℝ}
    (hr : ExhaustionFunction k r) {t : ℝ} (ht : 0 < t) :
    (fun x => max (t * r x) (-1)) ∈ admissibleTests k Ω := by
  constructor
  · have h := ((N.scale hr.admissible t ht).1).maximum (N.constant 1).1
    convert h using 1
    ext x
    simp only [liftField,Pi.sup_apply,constantField,← EReal.coe_mul]
    rcases le_total (t * r x) (-1) with hl|hl
    · rw [max_eq_right hl,sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr hl)]
    · rw [max_eq_left hl,sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr hl)]
  · intro x
    exact ⟨le_max_right _ _,max_le (mul_nonpos_of_nonneg_of_nonpos ht.le (hr.negative x).le)
      (by norm_num)⟩

theorem order (C : Calculus k Ω M) (hΩ : Hyperconvex k Ω) (hk : 1 ≤ k)
    (W : WeightedOrder k Ω M) (hu : BoundaryClass k M u) (hv : Phi k v)
    (h : u ≤ v) (nv : v ≤ 0) : BoundaryClass k M v ∧ M v univ ≤ M u univ := by
  obtain ⟨f,g,hf,hg,fg,lf,lg,bf,bg,_,hc⟩ := BoundaryApprox.pair C hΩ.1 hu hv h nv
  obtain ⟨r,hr,ha,hn,hz⟩ := hΩ.2.2.2.2
  have he : ExhaustionFunction k r := ⟨hr,ha,hn,hz⟩
  refine ⟨⟨hv,g,hg,lg,bg⟩,BoundaryMass.of_exhaustion bf
    (C.continuity (fun i => (hf i).1) hu.1 lf) (C.continuity (fun i => (hg i).1) hv lg)
    (C.graph hv).radon.2.1 he ?_⟩
  intro t ht i
  have hw := W (hf i) (hg i) (fg i) (hc i) _
    ((continuous_const.mul hr).max continuous_const) (weight_test (Homogeneity.laws hΩ.1 C hk) he ht)
  have eq : BoundaryMass.weight r t = fun x => ENNReal.ofReal (-max (t * r x) (-1)) := by
    funext x
    unfold BoundaryMass.weight
    congr 1
    rw [neg_mul]
    rcases le_total (t * r x) (-1) with h1|h1
    · rw [max_eq_right h1,min_eq_left (by linarith)]
      simp
    · rw [max_eq_left h1,min_eq_right (by linarith)]
  rw [eq]
  exact hw

theorem sign (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (Q : StrictTest k Ω M) (hΩ : IsOpen Ω) (hk : 1 ≤ k) (hu : BoundaryClass k M u) :
    u ≤ 0 := by
  let _ := hΩ.locallyCompactSpace
  obtain ⟨ha,f,hf,hl,_⟩ := hu
  have h0 : Phi k (0 : FieldOn Ω) ∧ M 0 = 0 := by
    have hz := (Homogeneity.laws hΩ C hk).constant 0
    have hz' : constantField Ω 0 = 0 := by ext x; simp [constantField]
    rw [hz'] at hz
    exact hz
  have hnf (i : ℕ) : f i ≤ 0 :=
    compare_collar C P Q (hf i).1 h0.1
      (zeroTrace_collar (hf i).2.1 (tendsto_const_nhds (x := (0:EReal)))) (by rw [h0.2]; exact bot_le)
  apply C.reps ha h0.1
  obtain ⟨K,hK,hcov⟩ := isSigmaCompact_univ (X := Ω)
  rw [← Measure.restrict_univ (μ := dx Ω),← hcov,ae_restrict_iUnion_iff]
  intro j
  have h : (∫⁻ x in K j, ENNReal.ofReal (u x).toReal ∂dx Ω) ≤ 0 := by
    apply ge_of_tendsto (hl _ (hK j))
    refine Eventually.of_forall fun i => lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
    have hle := EReal.toReal_nonpos (hnf i x)
    linarith [neg_le_abs ((f i x).toReal - (u x).toReal)]
  have he := (lintegral_eq_zero_iff ha.upper.measurable.ereal_toReal.ennreal_ofReal).mp
    (nonpos_iff_eq_zero.mp h)
  filter_upwards [he,ae_restrict_of_ae (C.graph ha).finiteAE] with x hx hfin
  have hx' := ENNReal.ofReal_eq_zero.mp hx
  exact (EReal.coe_toReal (ha.noTop x) hfin).symm.le.trans (EReal.coe_nonpos.mpr hx')

theorem laws (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (hΩ : Hyperconvex k Ω) (hk : 1 ≤ k) (hn : k ≤ n) (W : WeightedOrder k Ω M) :
    BoundaryLaws k Ω M := by
  obtain ⟨q,d⟩ := Quadratic.tests hΩ.1 hΩ.2.2.2.1 hn C
  exact ⟨d,fun hu => sign C P q hΩ.1 hk hu, fun hu hv => order C hΩ hk W hu hv⟩

end Hessian.Boundary
