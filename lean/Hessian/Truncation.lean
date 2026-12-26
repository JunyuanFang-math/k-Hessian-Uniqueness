import Hessian.Levels

/-! The truncations and their level measures in Proposition 5.4. The proof of
the reverse implication uses closure of the boundary class under sequences
of bounded mass. That result is supplied separately in Existence. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
  {u : FieldOn Ω} {d s : Measure Ω}

def constantField (Ω : Set (Point n)) (t : ℝ) : FieldOn Ω := fun _ => ↑(-t)

/-- Scalar rules for the Hessian of constants and positive dilations. -/
structure Normalization (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  constant : ∀ t : ℝ, Phi k (constantField Ω t) ∧ M (constantField Ω t) = 0
  scale : ∀ {w : FieldOn Ω}, Phi k w → ∀ t : ℝ, 0 < t →
    Phi k (fun x => ↑t * w x) ∧ M (fun x => ↑t * w x) = (ENNReal.ofReal t ^ k) • M w

def cap (k : ℕ) (M : FieldOn Ω → Measure Ω) := capacity M (admissibleTests k Ω)

structure Decomposes (k : ℕ) (M : FieldOn Ω → Measure Ω) (d s : Measure Ω) : Prop where
  diffuse : ∀ E, cap k M E = 0 → d E = 0
  singular : ∃ S, cap k M S = 0 ∧ s Sᶜ = 0

theorem cut_phi (N : Normalization k Ω M) (hu : Phi k u) (t : ℝ) :
    Phi k (cut u t) := hu.maximum (N.constant t).1

theorem cut_nonpos (h : u ≤ 0) {t : ℝ} (ht : 0 < t) : cut u t ≤ 0 :=
  sup_le h (fun _ => EReal.coe_nonpos.mpr (neg_nonpos.mpr ht.le))

theorem cut_mem (B : BoundaryLaws k Ω M) (N : Normalization k Ω M)
    (h : BoundaryClass k M u) {t : ℝ} (ht : 0 < t) : BoundaryClass k M (cut u t) :=
  (B.upward h (cut_phi N h.1 t) le_sup_left (cut_nonpos (B.sign h) ht)).1

theorem cut_L1 (C : Calculus k Ω M) (hu : Phi k u) {t : ℕ → ℝ}
    (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop atTop) :
    LocalL1 (dx Ω) (fun i => cut u (t i)) u := by
  intro K hK
  let b := fun x => ENNReal.ofReal |(u x).toReal|
  have hb : (∫⁻ x in K, b x ∂dx Ω) ≠ ∞ := by
    simpa [b, Real.norm_eq_abs] using
      ((hasFiniteIntegral_iff_norm _).mp ((C.graph hu).integrable K hK).hasFiniteIntegral).ne
  have hm := hu.upper.measurable
  rw [← lintegral_zero (μ := (dx Ω).restrict K)]
  refine tendsto_lintegral_of_dominated_convergence b (fun i =>
    ((show Measurable (cut u (t i)) from hm.sup measurable_const).ereal_toReal.sub hm.ereal_toReal).norm.ennreal_ofReal) ?_ hb ?_
  · intro i
    filter_upwards [ae_restrict_of_ae (C.graph hu).finiteAE] with x hx
    apply ENNReal.ofReal_le_ofReal
    change |(u x ⊔ ↑(-t i)).toReal - (u x).toReal| ≤ |(u x).toReal|
    rcases le_total (u x) (↑(-t i) : EReal) with h | h
    · rw [sup_eq_right.mpr h, EReal.toReal_coe]
      have le := EReal.toReal_le_toReal h hx (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at le
      rw [abs_of_nonneg (sub_nonneg.mpr le), abs_of_nonpos (le.trans (neg_nonpos.mpr (hp i).le))]
      linarith [hp i]
    · rw [sup_eq_left.mpr h]; simp
  · filter_upwards [ae_restrict_of_ae (C.graph hu).finiteAE] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop (-(u x).toReal))] with i hi
    have hle : (↑(-t i) : EReal) ≤ u x :=
      (EReal.coe_le_coe (neg_le.mp hi)).trans_eq (EReal.coe_toReal (hu.noTop x) hx)
    have hxcut : cut u (t i) x = u x := sup_eq_left.mpr hle
    simp [hxcut]

theorem cut_test (N : Normalization k Ω M) (hu : Phi k u) (hu0 : u ≤ 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ z ∈ admissibleTests k Ω, M (cut u t) = ENNReal.ofReal t ^ k • M (liftField z) := by
  let z := fun x => (cut u t x).toReal / t
  have hfin (x : Ω) : cut u t x ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_sup_right : (↑(-t) : EReal) ≤ cut u t x)).ne'
  have coe (x : Ω) := EReal.coe_toReal ((cut_phi N hu t).noTop x) (hfin x)
  have he : liftField z = fun x => (↑(t⁻¹) : EReal) * cut u t x := by
    funext x
    unfold liftField z
    rw [div_eq_inv_mul, EReal.coe_mul, coe]
  have hz : Phi k (liftField z) := he.symm ▸ (N.scale (cut_phi N hu t) _ (inv_pos.mpr ht)).1
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro x
    have hn := EReal.toReal_le_toReal (cut_nonpos hu0 ht x) (hfin x) EReal.zero_ne_top
    have hl := EReal.toReal_le_toReal (le_sup_right : (↑(-t) : EReal) ≤ cut u t x)
      (EReal.coe_ne_bot _) ((cut_phi N hu t).noTop x)
    rw [EReal.toReal_coe] at hl
    change -t ≤ (cut u t x).toReal at hl
    refine ⟨(le_div_iff₀ ht).mpr (by linarith), div_nonpos_of_nonpos_of_nonneg ?_ ht.le⟩
    simpa using hn
  · have hh : (fun x => (↑t : EReal) * liftField z x) = cut u t := by
      funext x
      unfold liftField z
      rw [← EReal.coe_mul, mul_div_cancel₀ _ ht.ne', coe]
    exact (congrArg M hh.symm).trans (N.scale hz t ht).2

theorem cap_pole (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (N : Normalization k Ω M)
    (hk : 1 ≤ k) (hu : BoundaryClass k M u) : cap k M (pole u) = 0 := by
  let _ := boundary_finite C hu
  have hzero : constantField Ω 0 = 0 := by funext; simp [constantField]
  have hh := N.constant 0
  rw [hzero] at hh
  have D := testInputs C P B hh.1 le_rfl hu
  have bound (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal t ^ k * cap k M (pole u) ≤ M u univ := by
    have q := quantitative_comparison D ht
    rw [hh.2, Measure.sub_zero] at q
    apply le_trans _ q
    apply mul_le_mul_right
    apply capacity_mono
    intro x hx
    change u x = ⊥ at hx
    simpa [gapSet, hx] using EReal.bot_lt_coe (-t)
  by_contra hn
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (measure_ne_top (M u) univ)
  have fin : cap k M (pole u) ≠ ∞ := by
    have h := bound 1 one_pos
    simp at h
    exact ne_top_of_le_ne_top (measure_ne_top (M u) univ) h
  have hpos := ENNReal.toReal_pos hn fin
  let t := 1 + ((m : ℝ) + 1) / (cap k M (pole u)).toReal
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hineq := ENNReal.toReal_mono (measure_ne_top (M u) univ) (bound t (by linarith))
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ t)] at hineq
  have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top (M u) univ) (ENNReal.natCast_ne_top m)).mpr hm
  rw [ENNReal.toReal_natCast] at hlt
  have hpow : t ≤ t ^ k := by simpa using pow_le_pow_right₀ ht hk
  have hmul := (mul_le_mul_of_nonneg_right hpow hpos.le).trans hineq
  unfold t at hmul
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith

end Hessian
