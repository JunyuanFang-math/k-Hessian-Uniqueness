import Hessian.BallTail
import Hessian.BallLayer
import Hessian.BallComparison
import Hessian.RegChartSpace

/-! The zero-boundary estimate used in Lemma 4.3. For k ≥ 2 the quadratic
comparison bound on distribution functions is summable. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg
open TW2Bridge ClassicalBounds Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

def plane (ι : Type*) [Fintype ι] : Point (Fintype.card (Unit ⊕ ι)) ≃L[ℝ] Space ι :=
  (coord _).symm.trans (changeBasis ι).toContinuousLinearEquiv

theorem plane_volume (ι : Type*) [Fintype ι] :
    MeasurePreserving (plane ι) volume volume :=
  (changeBasis ι).measurePreserving.comp (coord_symm_volume _)

omit [DecidableEq ι] in
theorem plane_norm (z : Point N) : ‖plane ι z‖^2 = Quadratic.normSq z := by
  change ‖changeBasis ι ((coord N).symm z)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq]
  simp only [Quadratic.normSq,sq]
  rfl

theorem plane_d2 (p : Y → ℝ) (x : Point N) :
    hessian (p ∘ plane ι) x = D2 p (plane ι x) := by
  have he : (p ∘ plane ι) ∘ coord N = p ∘ changeBasis ι := by
    ext y
    simp [plane]
  have h := hess_comp (p ∘ plane ι) ((coord N).symm x)
  rw [he, ContinuousLinearEquiv.apply_symm_apply, changeBasis_H] at h
  exact h.symm

private theorem zero_smooth (hk : 1 ≤ k) (R : ℝ) :
    smooth k R (fun _ : Y => 0) ∧ ∀ y : Y, op k (fun _ => 0) y = 0 := by
  have hz (y : Y) : D2 (fun _ => 0) y = 0 := by
    ext i j
    simp [D2]
  have hs (j : ℕ) (hj : 1 ≤ j) : sigma j (0 : Mat N) = 0 := by
    have h := Chain.sigma_smul j (1 : Mat N) (0 : ℝ)
    simpa [zero_pow (by omega : j ≠ 0)] using h
  refine ⟨⟨continuousOn_const,contDiffOn_const,fun y _ => ?_⟩,fun y => ?_⟩
  · rw [hz]
    exact ⟨by simp,fun j hj _ => (hs j hj).ge⟩
  · rw [op,hz,hs k hk]

omit [DecidableEq ι] in
theorem compact_below {R : ℝ} {p : Y → ℝ}
    (hp : ContinuousOn p (closedBall 0 R)) (hb : ∀ y ∈ sphere 0 R, p y = 0)
    {a : ℝ} (ha : 0 < a) :
    IsCompact {x : (plane ι ⁻¹' ball 0 R) |
      (p ∘ plane ι) x.val ≤ Quadratic.q a (-(a * (R^2+1))) x.val} := by
  let e := plane ι
  let D := e ⁻¹' closedBall 0 R
  let q : Point N → ℝ := Quadratic.q a (-(a * (R^2+1)))
  have hc : IsCompact D := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 R)
  have hcl : IsClosed {x | x ∈ D ∧ (p ∘ e) x ≤ q x} :=
    hc.isClosed.isClosed_le (hp.comp e.continuous.continuousOn (fun _ h => h))
      (Quadratic.smooth _ _).continuous.continuousOn
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert hc.of_isClosed_subset hcl (fun _ h => h.1) using 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨ball_subset_closedBall z.property,hz⟩
  · rintro ⟨hx,hq⟩
    have hx' : dist (e x) 0 ≤ R := hx
    have hi : e x ∈ ball 0 R := by
      refine lt_of_le_of_ne hx' fun he => ?_
      have hz := hb (e x) he
      change p (e x) ≤ a * Quadratic.normSq x + -(a * (R^2 + 1)) at hq
      rw [hz,← plane_norm (ι := ι),← dist_zero_right,he] at hq
      linarith
    exact ⟨⟨x,hi⟩,hq,rfl⟩

/-- The mass inequality on a ball uses no boundary derivatives. -/
theorem ball_mass (hk : 2 ≤ k) (hkn : k ≤ N) (R : ℝ) (hr : 0 < R) :
    ∃ L : ℝ, ∀ p : Y → ℝ, smooth k R p → (∀ y ∈ sphere 0 R, p y = 0) →
      IntegrableOn (op k p) (ball 0 R) volume →
      (∫ y in ball 0 R, |p y|)^k ≤ L * ∫ y in ball 0 R, op k p y := by
  let e := plane ι
  let Ω := e ⁻¹' ball 0 R
  have ho : IsOpen Ω := isOpen_ball.preimage e.continuous
  let j : Ω → Y := e ∘ Subtype.val
  have he : MeasurableEmbedding j :=
    e.toHomeomorph.measurableEmbedding.comp ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hm : MeasurePreserving j (dx Ω) (volume.restrict (ball 0 R)) :=
    ((plane_volume ι).restrict_preimage measurableSet_ball).comp
      (measurePreserving_subtype_coe ho.measurableSet)
  let _ : IsFiniteMeasure (dx Ω) := by
    constructor
    have ha := hm.measure_preimage_emb he univ
    rw [preimage_univ,Measure.restrict_apply_univ] at ha
    exact ha.trans_lt measure_ball_lt_top
  obtain ⟨C,hC⟩ := layer_bound (dx Ω) hk
  let b := (R^2+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let D := (2*b)^k * (Nat.choose N k : ℝ)
  have hD : 0 < D := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  refine ⟨C / D, ?_⟩
  intro p hp hz hi
  have hk' : 1 ≤ k := by omega
  obtain ⟨hzs,hzo⟩ := zero_smooth (ι := ι) hk' R
  have hnon := Liouville.Euclidean.comparison hk' hkn R hr p _ hp hzs
    (fun y hy => (hz y hy).le) (fun y hy => by rw [hzo]; exact (hp.2.2 y hy).2 k hk' le_rfl)
  have hj (x : Ω) : j x ∈ ball 0 R := x.property
  have hdiff : ∀ x ∈ Ω, ContDiffAt ℝ 2 (p ∘ e) x := fun x hx =>
    ((hp.2.1.contDiffAt (isOpen_ball.mem_nhds (show e x ∈ ball 0 R from hx))).of_le
      (by simp)).comp x e.contDiff.contDiffAt
  have hadm : ∀ x ∈ Ω, closedCone k (hessian (p ∘ e) x) := by
    intro x hx
    rw [plane_d2]
    exact (hp.2.2 _ hx).2
  have hid (x : Ω) : F k (p ∘ e) x.val = op k p (j x) := by
    rw [F,plane_d2]
    rfl
  have hint : Integrable (fun x : Ω => F k (p ∘ e) x.val) (dx Ω) := by
    simp_rw [hid]
    exact (hm.integrable_comp_emb he).mpr hi
  have hn : 0 ≤ ∫ x in ball 0 R, op k p x :=
    setIntegral_nonneg measurableSet_ball fun y hy => (hp.2.2 y hy).2 k hk' le_rfl
  have hc : Continuous (p ∘ j) := continuous_iff_continuousAt.mpr fun x =>
    (hp.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (hj x))).comp
      (e.continuous.comp continuous_subtype_val).continuousAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 R).bddAbove_image hp.1.abs
  rw [← hm.integral_comp he (fun y => |p y|),div_mul_eq_mul_div,mul_div_assoc]
  apply hC (fun x => |p (j x)|) hc.abs.measurable (fun _ => abs_nonneg _)
    ⟨B,fun x => hB ⟨j x,ball_subset_closedBall (hj x),rfl⟩⟩ _ (div_nonneg hn hD.le)
  intro t ht
  have hat := mul_pos ht hb
  have hq := quadratic_tail hk' hkn ho (p ∘ e) hdiff hadm hint hat _
    (compact_below hp.1 hz hat)
  have hd : -(t*b * (R^2+1)) = -t := by
    unfold b
    rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  have hs : {x : Ω | (p ∘ e) x.val < -t} = {x : Ω | t < |p (j x)|} := by
    ext x
    simp only [mem_ofPred_eq, abs_of_nonpos (hnon _ (hj x))]
    change p (j x) < -t ↔ t < -p (j x)
    constructor <;> intro h <;> linarith
  rw [hd,hs] at hq
  simp_rw [hid] at hq
  rw [hm.integral_comp he (op k p)] at hq
  apply (le_div_iff₀ hD).mpr
  refine le_trans (le_of_eq ?_) hq
  unfold D
  rw [show 2 * (t*b) = t * (2*b) by ring,mul_pow]
  ring

end Hessian.Reg
