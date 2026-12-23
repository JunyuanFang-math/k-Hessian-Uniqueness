import ExistWeakUnitDef
import Hessian.SpaceScale

/-! Translation and dilation for continuous k-convex solutions.
Using the smooth approximation graph avoids any differentiability
assumption on the solution itself. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n k : ℕ} {D U : Set (Point n)}

namespace ChangeBall

def affine (a : Point n) (r : ℝ) (x : Point n) : Point n := a + r • x

theorem smooth (a : Point n) (r : ℝ) : ContDiff ℝ 2 (affine a r) :=
  contDiff_const.add (contDiff_id.const_smul r)

theorem derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Point n → Y) (a : Point n) (r : ℝ) :
    fderiv ℝ (u ∘ affine a r) = r • (fderiv ℝ u ∘ affine a r) := by
  funext x
  change fderiv ℝ (fun y => u (a + r • y)) x = _
  rw [fderiv_comp_smul (f := fun z => u (a + z)), fderiv_comp_add_left]
  rfl

theorem hess (p : Point n → ℝ) (a : Point n) (r : ℝ) (x : Point n) :
    hessian (p ∘ affine a r) x = r^2 • hessian p (affine a r x) := by
  unfold hessian
  rw [derivative,fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ p ∘ affine a r) r,
    derivative,smul_smul,← sq]
  rfl

theorem zoom_hess (p : Point n → ℝ) (a : Point n) {r : ℝ} (hr : 0 < r) (x : Point n) :
    hessian (r^2 • (p ∘ Tangent.zoom a r)) x = hessian p (Tangent.zoom a r x) := by
  have he : Tangent.zoom a r = affine (-(r⁻¹ • a)) r⁻¹ := by
    funext z
    simp [Tangent.zoom,affine,sub_eq_add_neg,add_comm]
  rw [he,Homogeneity.d2,hess,smul_smul,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_smul]

variable (e : D ≃ₜ U) {a : Point n} {r : ℝ} (hr : 0 < r)
    (he : ∀ x : D, (e x).val = Tangent.zoom a r x.val)

include he hr

theorem inv (y : U) : (e.symm y).val = affine a r y.val := by
  have h := he (e.symm y)
  rw [e.apply_symm_apply] at h
  unfold affine
  rw [h,Tangent.zoom,smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem map_vol (hD : IsOpen D) (hU : IsOpen U) :
    (dx D).map e = ENNReal.ofReal (r ^ n) • dx U := by
  have hdim : Module.finrank ℝ (Point n) = n := by simp [Point]
  have hμ := Reg.zoom_volume volume a hr
  rw [hdim] at hμ
  have hm := MeasurableEmbedding.subtype_coe hU.measurableSet
  ext S hS
  have hp : (Subtype.val : D → Point n) '' (e ⁻¹' S) =
      Tangent.zoom a r ⁻¹' ((Subtype.val : U → Point n) '' S) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,hx,he x⟩
    · rintro ⟨y,hy,hyz⟩
      refine ⟨e.symm y,by simpa using hy,?_⟩
      rw [inv e hr he,affine,hyz,Tangent.zoom,smul_inv_smul₀ hr.ne',add_sub_cancel]
  rw [e.measurableEmbedding.map_apply,dx,dx,
    (MeasurableEmbedding.subtype_coe hD.measurableSet).comap_apply,
    hp,← Measure.map_apply (Tangent.zoom_continuous a r).measurable (hm.measurableSet_image' hS),
    hμ,smul_apply,smul_apply,hm.comap_apply]

theorem integral (hD : IsOpen D) (hU : IsOpen U)
    {S : Set D} (hS : MeasurableSet S) (f : U → ℝ≥0∞) :
    (∫⁻ x in S, f (e x) ∂dx D) = ENNReal.ofReal (r ^ n) * ∫⁻ y in e '' S, f y ∂dx U := by
  have hm := e.measurableEmbedding
  have h := Measure.restrict_map (μ := dx D) hm.measurable (hm.measurableSet_image' hS)
  rw [e.preimage_image,map_vol e hr he hD hU,Measure.restrict_smul] at h
  rw [← hm.lintegral_map,← h,lintegral_smul_measure,smul_eq_mul]

theorem phi (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    {u : U → ℝ} (hc : Continuous u) (hu : Phi k (liftField u)) :
    Phi k (liftField (fun x => r^2 * u (e x))) := by
  apply (paperPhi_iff hk hkn hD).mp
  refine ⟨(continuous_coe_real_ereal.comp
    (continuous_const.mul (hc.comp e.continuous))).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,fun x => ⟨x,mem_connectedComponent,EReal.coe_ne_bot _⟩,?_⟩
  intro x f hf hx hl
  let q := (r^2)⁻¹ • (f ∘ affine a r)
  have hx' : affine a r (e x).val = x.val := by rw [← inv e hr he,e.symm_apply_apply]
  have hq : ContDiffAt ℝ 2 q (e x).val := by
    have h : ContDiffAt ℝ 2 f (affine a r (e x).val) := hx'.symm ▸ hf
    exact contDiffAt_const.smul (h.comp _ (smooth a r).contDiffAt)
  have ht : liftField u (e x) = ↑(q (e x).val) := by
    simp only [q,Pi.smul_apply,smul_eq_mul,Function.comp_apply,hx',liftField]
    simp only [liftField,EReal.coe_eq_coe_iff] at hx
    rw [← hx,inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]
  have ht' : ∀ᶠ z in 𝓝 (e x), liftField u z ≤ ↑(q z.val) := by
    have hcont := e.symm.continuous.continuousAt (x := e x)
    rw [ContinuousAt,e.symm_apply_apply] at hcont
    filter_upwards [hcont.eventually hl] with z hz
    simp only [liftField,EReal.coe_le_coe_iff,e.apply_symm_apply,inv e hr he] at hz
    simp only [q,Pi.smul_apply,smul_eq_mul,Function.comp_apply,liftField,EReal.coe_le_coe_iff]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hr)).mpr hz
  have had := Approx.test_smooth hu hq ht ht'
  unfold q at had
  rw [Homogeneity.d2,hess,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'),one_smul,hx'] at had
  exact had

variable (hD : IsOpen D) (hU : IsOpen U)
include hD hU

/-- The same smooth approximants may be used on corresponding compact subsets. -/
theorem approximation {u : U → ℝ} {p : ℕ → Point n → ℝ}
    (hp : Approximates k (liftField u) p) :
    Approximates k (liftField (fun x => r^2 * u (e x)))
      (fun i => r^2 • (p i ∘ Tangent.zoom a r)) := by
  constructor
  · intro K hK
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (r^n))
      (hp.1 _ (hK.image e.continuous)) (Or.inr ENNReal.ofReal_ne_top)
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (r^2)) h
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero,mul_zero] at ht
    refine ht.congr fun i => ?_
    simp only [EReal.toReal_coe,liftField]
    rw [← integral e hr he hD hU hK.measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,he,← mul_sub,abs_mul,
      abs_of_nonneg (sq_nonneg r),ENNReal.ofReal_mul (sq_nonneg r)]
  · intro K hK
    filter_upwards [hp.2 _ (hK.image e.continuous)] with i hi
    intro x hx
    obtain ⟨hd,ha⟩ := hi _ (mem_image_of_mem e hx)
    rw [he] at hd ha
    have hz : ContDiff ℝ 2 (Tangent.zoom a r) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact ⟨contDiffAt_const.smul (hd.comp _ hz.contDiffAt),by rwa [zoom_hess _ _ hr]⟩

theorem smooth_mass (k : ℕ) (p : Point n → ℝ) {S : Set D} (hS : MeasurableSet S) :
    smoothMeasure k D (r^2 • (p ∘ Tangent.zoom a r)) S =
      ENNReal.ofReal (r^n) * smoothMeasure k U p (e '' S) := by
  rw [smoothMeasure,smoothMeasure,withDensity_apply _ hS,
    withDensity_apply _ (e.measurableEmbedding.measurableSet_image' hS),
    ← integral e hr he hD hU hS]
  apply lintegral_congr
  intro x
  rw [F,F,zoom_hess _ _ hr,he]

theorem data_mass (f : Point n → ℝ) {S : Set D} (hS : MeasurableSet S) :
    dataMeasure D f S = ENNReal.ofReal (r^n) * dataMeasure U (f ∘ affine a r) (e '' S) := by
  rw [dataMeasure,dataMeasure,withDensity_apply _ hS,
    withDensity_apply _ (e.measurableEmbedding.measurableSet_image' hS),
    ← integral e hr he hD hU hS]
  apply lintegral_congr
  intro x
  rw [Function.comp_apply,← inv e hr he,e.symm_apply_apply]

/-- A continuous admissible solution on U gives one on D, with the density
transformed by composition alone. The r² in the function cancels the two
derivative factors and both measures acquire the same Jacobian. -/
theorem density (hk : 1 ≤ k) (hkn : k ≤ n) {u : U → ℝ}
    (hc : Continuous u) (hu : Phi k (liftField u)) (f : Point n → ℝ)
    (hf : hessianMeasure k (liftField u) = dataMeasure U (f ∘ affine a r)) :
    hessianMeasure k (liftField (fun x => r^2 * u (e x))) = dataMeasure D f := by
  let _ := hD.locallyCompactSpace
  have hg := hessian_graph hk hkn hU hu
  have hg' := hessian_graph hk hkn hD (phi e hr he hk hkn hD hc hu)
  obtain ⟨p,hp⟩ := hg.approx
  have hw := (hg.weak _ hp).scale (c := ENNReal.ofReal (r^n))
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' ENNReal.ofReal_ne_top
  have hw' := hg'.weak _ (approximation e hr he hD hU hp)
  let _ := hg.radon.1
  let _ : IsFiniteMeasureOnCompacts (dataMeasure D f) := by
    constructor
    intro K hK
    rw [data_mass e hr he hD hU f hK.measurableSet,← hf]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.image e.continuous).measure_lt_top
  refine hw'.unique ?_ hg'.radon (Locality.radon_of_compact _)
  constructor
  · intro K hK
    simp_rw [smooth_mass e hr he hD hU k _ hK.measurableSet,
      data_mass e hr he hD hU f hK.measurableSet,← hf]
    exact hw.1 _ (hK.image e.continuous)
  · intro S hS
    simp_rw [smooth_mass e hr he hD hU k _ hS.measurableSet,
      data_mass e hr he hD hU f hS.measurableSet,← hf]
    exact hw.2 _ (e.isOpenMap _ hS)

end ChangeBall

/-- The solution and trace are continuous in the measure formulation. -/
def WeakBallData (k : ℕ) (D : Set (Point n)) (f g : Point n → ℝ) : Prop :=
  ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
    hessianMeasure k (liftField p) = dataMeasure D f ∧
    Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

/-- Pull a continuous solution back from the unit ball. The density is
composed with the affine map and the boundary data are divided by r². -/
theorem weak_rescale (hk : 1 ≤ k) (hkn : k ≤ n) (a : TW2.Space n) {r : ℝ} (hr : 0 < r)
    (f g : Point n → ℝ)
    (h : let U := coord n '' ball 0 1
         let A := fun y : Point n => coord n a + r • y
         MapsTo A (closure U) (closure (coord n '' ball a r)) →
           WeakBallData k U (f ∘ A) (fun y => g (A y) / r^2)) :
    WeakBallData k (coord n '' ball a r) f g := by
  let U := coord n '' ball 0 1
  let D := coord n '' ball a r
  let A := ChangeBall.affine (coord n a) r
  let B := Tangent.zoom (coord n a) r
  have hAB (x : Point n) : A (B x) = x := by
    rw [show A (B x) = coord n a + r • r⁻¹ • (x - coord n a) from rfl,
      smul_inv_smul₀ hr.ne',add_sub_cancel]
  have hBA (y : Point n) : B (A y) = y := by
    rw [show B (A y) = r⁻¹ • (coord n a + r • y - coord n a) from rfl,
      add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have hA : Continuous A := (ChangeBall.smooth _ _).continuous
  have hB : Continuous B := Tangent.zoom_continuous _ _
  have hAU : MapsTo A U D := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨a + r • y,?_,by simp [A,ChangeBall.affine]⟩
    rw [mem_ball,dist_zero_right] at hy
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left hy hr).trans_eq (mul_one r)
  have hBD : MapsTo B D U := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨r⁻¹ • (x - a),?_,by simp [B,Tangent.zoom]⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr,mul_one,← dist_eq_norm]
    exact hx
  let e : D ≃ₜ U :=
    { toFun := hBD.restrict B D U
      invFun := hAU.restrict A U D
      left_inv := fun x => Subtype.ext (hAB x.val)
      right_inv := fun y => Subtype.ext (hBA y.val)
      continuous_toFun := hB.restrict hBD
      continuous_invFun := hA.restrict hAU }
  have he (x : D) : (e x).val = Tangent.zoom (coord n a) r x.val := rfl
  obtain ⟨u,hc,hu,hm,ht⟩ := h (hAU.closure hA)
  have hD : IsOpen D := Poisson.open_ball _ _
  have hU : IsOpen U := Poisson.open_ball _ _
  refine ⟨fun x => r^2 * u (e x),continuous_const.mul (hc.comp e.continuous),
    ChangeBall.phi e hr he hk hkn hD hc hu,
    ChangeBall.density e hr he hD hU hk hkn hc hu f hm,?_⟩
  have hco : Tendsto e (cocompact D) (cocompact U) := e.map_cocompact.le
  have hz := (ht.comp hco).const_mul (r^2)
  rw [mul_zero] at hz
  refine hz.congr fun y => ?_
  change r^2 * (u (e y) - g (A (B y.val)) / r^2) = r^2 * u (e y) - g y.val
  rw [hAB,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]

theorem polynomial_trace_pull {g : Point n → ℝ} {l : ℕ}
    (hg : g ∈ Poisson.P n l) (a : Point n) (r : ℝ) :
    (fun y => g (a + r • y) / r^2) ∈ Poisson.P n l := by
  have he : (fun y => g (a + r • y) / r^2) = (r^2)⁻¹ • (g ∘ (fun y => a + r • y)) := by
    funext y
    rw [Pi.smul_apply,smul_eq_mul,Function.comp_apply,div_eq_mul_inv,mul_comm]
  rw [he]
  exact (Poisson.P n l).smul_mem _ (Poisson.P_affine hg a r)

theorem dataMeasure_one (D : Set (Point n)) : dataMeasure D (fun _ => 1) = dx D := by
  unfold dataMeasure
  simp only [ENNReal.ofReal_one]
  exact withDensity_one

theorem one_balls_of_unit (hk : 1 ≤ k) (hkn : k ≤ n) (h : OneUnit n k) :
    OneBalls n k := by
  intro a r hr D g l hg
  rw [← dataMeasure_one D]
  apply weak_rescale hk hkn a hr (fun _ => 1) g
  intro U A _
  obtain ⟨u,hc,hu,hm,ht⟩ := h _ l (polynomial_trace_pull hg (coord n a) r)
  exact ⟨u,hc,hu,hm.trans (dataMeasure_one U).symm,ht⟩

theorem polynomial_balls_of_weak_unit (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : WeakPolynomialUnit n k) : PolynomialBalls n k := by
  intro a r hr D f g m l hf hg hp
  apply weak_rescale hk hkn a hr f g
  intro U A hA
  exact h (f ∘ A) _ m l (Poisson.P_affine hf (coord n a) r)
    (polynomial_trace_pull hg (coord n a) r) (fun x hx => hp _ (hA hx))

theorem existence_of_weak_polynomial_unit {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω) (h : WeakPolynomialUnit n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_polynomial_balls hk hkn ho (polynomial_balls_of_weak_unit hk hkn h) μ

end Hessian.Verified
