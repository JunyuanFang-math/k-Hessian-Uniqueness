import Hessian.ClassicalBounds

/-! For k = 1 the top energy is already the order-zero energy.
Split the integral of the squared quotient gradient at a fixed level
and use the compact upper bound for the total mass on the ball. -/
open MeasureTheory Filter Topology Metric Set
open Hessian.Descent Hessian.MatrixPart
noncomputable section
namespace Hessian.ClassicalBounds.Pair
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => EuclideanSpace ℝ (Unit ⊕ ι)
variable (P : Pair ι 1) (h : Estimates ι 1)
    {μ : Measure (EuclideanSpace ℝ (Unit ⊕ ι))} [IsFiniteMeasureOnCompacts μ]
    {ν : ℕ → Measure (EuclideanSpace ℝ (Unit ⊕ ι))} [∀ m, IsFiniteMeasureOnCompacts (ν m)]

include h

private theorem ratio_sq_integrable (m : ℕ) (R : ℝ) :
    IntegrableOn (fun x => ‖fderiv ℝ (P.ratio m) x‖ ^ 2) (closedBall 0 R) volume :=
  (((P.ratio_c h m).continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

/-- Local L² decay of the gradient of the quotient, with no descent in order. -/
theorem gradient_one
    (hupper : ∀ K, IsCompact K → ∀ ε : ℝ, μ.real K < ε →
      ∀ᶠ m in atTop, (ν m).real K < ε)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => P.z m x) atTop atBot)
    (hν : ∀ m K, IsCompact K → (ν m).real K = ∫ x in K, F 1 (P.w m) x)
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun m => ∫ x in closedBall 0 R, ‖fderiv ℝ (P.ratio m) x‖ ^ 2) atTop (𝓝 0) := by
  let K := closedBall (0 : Y) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let E := (P.T h).E 0
  let g := fun m x => ‖fderiv ℝ (P.ratio m) x‖ ^ 2
  have hid (m : ℕ) (x : Y) : E m x = |P.z m x| * g m x := by
    have hs := closure_symmetric (adm_closure h.dimension ((P.gz h m).2.2 x))
    exact (Step.Data.zero_energy hs (P.u m) (P.v m) x).trans
      (quotientEnergy_eq ((P.hu m).1.of_le (by norm_num)) ((P.hv m).1.of_le (by norm_num))
        (fun y => ((P.gz h m).2.1 y).ne) x)
  have he (m : ℕ) (x : Y) : 0 ≤ E m x := by
    rw [hid]
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hdom (m : ℕ) (S : Set Y) (hS : IsCompact S) :
      2 * (∫ x in S, E m x) ≤ (ν m).real S := by
    rw [hν m S hS]
    exact P.energy_dom h 0 le_rfl m hS
  let S := fun (L : ℝ) m => {x | -L ≤ P.z m x}
  have hc (m) := (P.gz h m).1.continuous
  have hS (L m) : IsClosed (S L m) := isClosed_le continuous_const (hc m)
  have hlow (L : ℝ) : Tendsto (fun m => ∫ x in S L m, E m x ∂volume.restrict K)
      atTop (𝓝 0) := by
    apply boundedLevels hupper hc P.anti hpoles hK L
    intro m
    refine ⟨integral_nonneg (he m), ?_⟩
    rw [Measure.restrict_restrict (hS L m).measurableSet, inter_comm]
    exact hdom m _ (hK.inter_right (hS L m))
  obtain ⟨y, _, hmax⟩ := hK.exists_isMaxOn (nonempty_closedBall.mpr hR.le)
    (hc 0).continuousOn
  let c := -P.z 0 y
  have hc0 : 0 < c := neg_pos.mpr ((P.gz h 0).2.1 y)
  have hz (m : ℕ) (x : Y) (hx : x ∈ K) : c ≤ |P.z m x| :=
    (neg_le_neg ((P.anti (Nat.zero_le m) x).trans (hmax hx))).trans (neg_le_abs _)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun m =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro ε hε
  let C := μ.real K + 1
  obtain ⟨L, hL⟩ := exists_gt (max 0 (C / (ε/2)))
  obtain ⟨hL0,hLC⟩ := max_lt_iff.mp hL
  have htail : C / L < ε/2 :=
    (div_lt_iff₀ hL0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos hε)).mp hLC)
  have ht := (hlow L).div_const c
  rw [zero_div] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hε),
    hupper K hK C (lt_add_one _)] with m hm hmass
  have hi : Integrable (E m) (volume.restrict K) := P.energy_int h 0 m hK
  have hg : Integrable (g m) (volume.restrict K) := P.ratio_sq_integrable h m R
  have hs := (hS L m).measurableSet
  have h₁ : (∫ x in S L m, g m x ∂volume.restrict K) < ε/2 := by
    apply lt_of_le_of_lt _ hm
    rw [← integral_div]
    apply integral_mono_ae hg.integrableOn (hi.integrableOn.div_const _)
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [le_div_iff₀ hc0, hid, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz m x hx) (sq_nonneg _)
  have h₂ : (∫ x in (S L m)ᶜ, g m x ∂volume.restrict K) < ε/2 := by
    have hbound : (∫ x in K, E m x) ≤ C := by
      linarith only [hdom m K hK, hmass, integral_nonneg (μ := volume.restrict K) (he m)]
    apply lt_of_le_of_lt _ htail
    apply le_trans _ (div_le_div_of_nonneg_right
      ((setIntegral_le_integral (s := (S L m)ᶜ) hi (Eventually.of_forall (he m))).trans hbound) hL0.le)
    rw [← integral_div]
    apply integral_mono_ae hg.integrableOn (hi.integrableOn.div_const _)
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    have hzx : P.z m x < -L := lt_of_not_ge hx
    have hl : L ≤ |P.z m x| := (le_neg.mpr hzx.le).trans (neg_le_abs _)
    rw [le_div_iff₀ hL0, hid, mul_comm]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  exact (integral_add_compl hs hg).symm.trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- The k = 1 case of the proportionality lemma for volume representatives. -/
theorem proportional_one
    (hu : Measurable P.U) (hv : Measurable P.V)
    (hupper : ∀ K, IsCompact K → ∀ ε : ℝ, μ.real K < ε →
      ∀ᶠ m in atTop, (ν m).real K < ε)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => P.z m x) atTop atBot)
    (hν : ∀ m K, IsCompact K → (ν m).real K = ∫ x in K, F 1 (P.w m) x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, P.U x = c * P.V x := by
  have hb (m : ℕ) (x : Y) : ‖P.ratio m x‖ ≤ 1 := by
    have hz := (P.gz h m).2.1 x
    rw [Real.norm_eq_abs, ratio, Pi.div_apply, abs_of_pos (div_pos_of_neg_of_neg
      ((P.hu m).2.1 x) hz), div_le_iff_of_neg hz, one_mul]
    exact add_le_of_nonpos_right ((P.hv m).2.1 x).le
  have hl : ∀ᵐ x ∂volume, Tendsto (fun m => P.ratio m x) atTop (𝓝 (P.U x / (P.U x + P.V x))) := by
    filter_upwards [P.lim] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact h3.div (h3.add h4) (add_neg h1 h2).ne
  obtain ⟨b, hconst⟩ := constantRatio (r := fun x => P.U x / (P.U x + P.V x))
    (hu.div (hu.add hv)) (P.ratio_c h) hb hl
    (fun m R _ => ⟨P.ratio_sq_integrable h m R, Eventually.of_forall fun _ => sq_nonneg _⟩)
    (fun _ _ => ⟨1, zero_lt_one, fun _ => Eventually.of_forall fun _ => (mul_one _).ge⟩)
    (P.gradient_one h hupper hpoles hν)
  obtain ⟨x, ⟨hx, hy, _⟩, hx'⟩ := (P.lim.and hconst).exists
  have hb0 : 0 < b := hx' ▸ div_pos_of_neg_of_neg hx (add_neg hx hy)
  have hb1 : b < 1 := by
    rw [← hx', div_lt_iff_of_neg (add_neg hx hy), one_mul]
    exact add_lt_of_neg_right _ hy
  refine ⟨b / (1-b), div_pos hb0 (sub_pos.mpr hb1), ?_⟩
  filter_upwards [P.lim, hconst] with y hy' hby
  have hid := (div_eq_iff (add_neg hy'.1 hy'.2.1).ne).mp hby
  rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr hb1).ne']
  linarith

end Hessian.ClassicalBounds.Pair
