import Hessian.LipCover
import Hessian.LipLimit
import Hessian.BallMollify
import Hessian.BallWeak
import Hessian.SpaceLaws

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

open MeasureTheory Liouville
open scoped ENNReal

/-- Local weak convergence to zero controls the mass on the full open ball. -/
theorem vanishing_mass (hk : 1 ≤ k) {u : Y → ℝ} {f : ℕ → Y → ℝ}
    (ha : Liouville.Euclidean.Approximates k u f)
    (hw : LocalWeak (fun i => volume.withDensity (fun x => ENNReal.ofReal (op k (f i) x)))
      (0 : Measure Y)) (R : ℝ) :
    Tendsto (fun i => ∫ x in ball 0 R, op k (f i) x) atTop (𝓝 0) := by
  have hp (i : ℕ) (x : Y) : 0 ≤ op k (f i) x := ((ha.1 i).2 x).2 _ hk le_rfl
  refine tendsto_order.mpr ⟨fun a h => Eventually.of_forall fun i =>
    h.trans_le (setIntegral_nonneg measurableSet_ball fun y _ => hp i y),?_⟩
  intro a h
  have hn : (0 : Measure Y) (closedBall 0 R) < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr h
  filter_upwards [(limsup_le_iff).mp (hw.1 _ (isCompact_closedBall 0 R)) _ hn] with i hi
  have hj : IntegrableOn (op k (f i)) (ball 0 R) volume :=
    (((op_smooth k (ha.1 i).1).continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  apply (ENNReal.ofReal_lt_ofReal_iff'.mp _).1
  rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (hp i)),
    ← withDensity_apply _ measurableSet_ball]
  exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) hi

omit [DecidableEq ι] in
private theorem rate {u : Y → ℝ} (K : ℝ)
    (hg : Tendsto (fun R : ℝ => mean volume u R / R) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => K*(mean volume u (3*R)+1)/R / (1/2 : ℝ)^(N+2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 3*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hi := (((hg.comp ht).const_mul 3).add
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul K
  have h := hi.div_const ((1/2 : ℝ)^(N+2))
  simp only [mul_zero,add_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply]
  field_simp


/-- The full sublinear Liouville estimate. This argument uses only
smooth admissible approximation, weak continuity and comparison of masses. -/
theorem direct (hk : 2 ≤ k) (hkn : k ≤ N)
    {u : Y → ℝ} (hu : realAdmissible k u) (hz : realMeasure k u = 0)
    (hg : Tendsto (fun R : ℝ => mean volume u R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, u x = c := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨b,hb,he,_⟩ := real_lift hu
  obtain ⟨hi,f,hf⟩ := ball_mollify hk' hkn hb he
  have hw := ball_weak hk' hkn hb he hf
  rw [← real_represent hk' hb he,hz] at hw
  have fi (R : ℝ) (i : ℕ) : IntegrableOn (f i) (ball 0 R) volume :=
    (((hf.1 i).1.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  obtain ⟨J,K,hJ,hK,hcontrol⟩ := cover_control hk hkn
  apply limit_constant (rate K hg)
  intro R hr
  have hR : 0 < R := zero_lt_one.trans_le hr
  let M := mean volume u (3*R) + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) one_pos
  have hbnd : ∀ᶠ i in atTop, mean volume (f i) (3*R) ≤ M :=
    (mean_tendsto (hi (3*R) (by positivity)) (fi (3*R))
      (hf.2 (3*R) (by positivity))).eventually_le_const (lt_add_one _)
  let w := fun i => cover R (K*M) J (f i)
  have wi (i : ℕ) : IntegrableOn (w i) (ball 0 R) volume :=
    ((cover_continuous hR (mul_pos hK hm) J (hf.1 i).1).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  obtain ⟨L,hL⟩ := hcontrol R hR
  have ht := (vanishing_mass hk' hf hw R).const_mul L
  rw [mul_zero] at ht
  have he0 : Tendsto (fun i => ∫ y in ball 0 R, |w i y - f i y|) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
    intro a ha
    filter_upwards [ht.eventually_lt_const (pow_pos ha k),hbnd] with i hi' hmean
    exact lt_of_pow_lt_pow_left₀ k ha.le
      ((hL M hm _ (hf.1 i).1 (hf.1 i).2 hmean).trans_lt hi')
  apply limit_on_ball hR (hi R hR) (fi R) wi (hf.2 R hR) he0
  exact Eventually.of_forall fun i => cover_diff hR (mul_pos hK hm) hJ (hf.1 i).1.continuous

theorem direct_on_unit (hk : 2 ≤ k) (hkn : k ≤ N) :
    Zoom.OnUnit volume (realMeasure (ι := ι) k) (realAdmissible k) := by
  constructor
  intro u hu hz hg
  obtain ⟨c,hc⟩ := direct hk hkn hu hz (sublinear hg)
  exact ⟨c, Measure.ae_smul_measure (ae_restrict_of_ae hc) _⟩

end Hessian.Reg.Perron
