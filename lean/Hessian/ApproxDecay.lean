import Hessian.ApproxHeat
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Integrability and decay estimates for the anisotropic heat kernel.
The ambient norm here is the product norm on coordinates. -/
open MeasureTheory Filter Topology Set Metric Matrix
noncomputable section
namespace Hessian.Approx
variable {n : ℕ} {B : Mat n}

theorem ker_cont (B : Mat n) (s : ℝ) : Continuous (ker B s) :=
  (ker_smooth B s).continuous

theorem ker_pos (B : Mat n) {s : ℝ} (hs : 0 < s) (z : Point n) :
    0 < ker B s z :=
  div_pos (Real.exp_pos _) (pow_pos hs n)

theorem q_coercive (hb : B.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ z, c * ‖z‖^2 ≤ q B z := by
  have hunit (z : Point n) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ sphere (0 : Point n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  by_cases he : (sphere (0 : Point n) 1).Nonempty
  · have hq : Continuous (q B) := by
      unfold q mulVec dotProduct
      fun_prop
    obtain ⟨v,hv,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn he hq.continuousOn
    have hv' : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hpos : 0 < q B v := by simpa [q] using hb.inv.dotProduct_mulVec_pos hv'
    refine ⟨_,hpos,fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz,q]
    have h : q B v ≤ q B (‖z‖⁻¹ • z) := hmin (hunit z hz)
    unfold q at h
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq, inv_pow, inv_mul_eq_div] at h
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mp h
  · refine ⟨1,one_pos,fun z => ?_⟩
    have hz : z = 0 := by_contra fun hn => he ⟨_,hunit z hn⟩
    simp [hz,q]

/-- Polynomial domination at any fixed scale. -/
private theorem exp_bound {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (p : ℕ) (hp : 0 < (p : ℝ)) {x y : ℝ} (hxy : c * x^2 ≤ y) :
    (1 + x^2)^p ≤ (s^2 * p / c + 1)^p * Real.exp (y / s^2) := by
  let a := y / s^2 / p
  let D := s^2 * p / c
  have hy : 0 ≤ y := (mul_nonneg hc.le (sq_nonneg _)).trans hxy
  have ha : 0 ≤ a := by unfold a; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hx : x^2 ≤ D * a := by
    unfold D a
    field_simp
    linarith
  have h : 1 + x^2 ≤ (D + 1) * Real.exp a :=
    (show 1 + x^2 ≤ (D + 1) * (a + 1) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (by positivity))
  have h' := pow_le_pow_left₀ (by positivity) h p
  rw [mul_pow, ← Real.exp_natCast_mul, show (p : ℝ) * a = y / s^2 from mul_div_cancel₀ _ hp.ne'] at h'
  exact h'

theorem ker_integrable_s (hb : B.PosDef) {s : ℝ} (hs : 0 < s) :
    Integrable (ker B s) := by
  obtain ⟨c,hc,hq⟩ := q_coercive hb
  let p := n + 1
  have hp : 0 < (p : ℝ) := by unfold p; positivity
  have hi : (Module.finrank ℝ (Point n) : ℝ) < 2 * (p : ℝ) := by
    simp only [Point, Module.finrank_pi, Fintype.card_fin, p, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let D := s^2 * p / c + 1
  refine ((integrable_rpow_neg_one_add_norm_sq hi).const_mul (D^p / s^n)).mono'
    (ker_cont B s).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (ker_pos B hs z), show -(2 * (p : ℝ)) / 2 = -(p : ℝ) by ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ker, neg_div, Real.exp_neg,
    div_mul_eq_mul_div, mul_comm (D^p), inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
  rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  exact exp_bound hc hs p hp (hq z)

theorem mass_pos (hb : B.PosDef) : 0 < mass B :=
  integral_pos_of_integrable_nonneg_ne_zero (ker_cont B 1)
    (ker_integrable_s hb one_pos) (fun z => (ker_pos B one_pos z).le)
    (ker_pos B one_pos 0).ne'

theorem heat_zero (B : Mat n) (f : Point n → ℝ) (x : Point n) :
    heat B f 0 x = mass B * f x := by
  simp only [heat, mass, zero_smul, sub_zero, integral_mul_const]

theorem heat_continuous (hb : B.PosDef) {f : Point n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (Function.uncurry (heat B f)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  let F := fun (p : ℝ × Point n) z => ker B 1 z * f (p.2 - p.1 • z)
  refine continuous_of_dominated (μ := volume) (F := F) (bound := fun z => ‖ker B 1 z‖ * C)
    (fun p => ?_) (fun p => Eventually.of_forall fun z => ?_)
    ((ker_integrable_s hb one_pos).norm.mul_const C) (Eventually.of_forall fun z => ?_)
  · exact ((ker_cont B 1).mul (hf.comp (continuous_const.sub
      (continuous_id.const_smul p.1)))).aestronglyMeasurable
  · unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact continuous_const.mul (hf.comp (continuous_snd.sub
      (continuous_fst.smul continuous_const)))

theorem ker_tail (hb : B.PosDef) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ z : Point n, d ≤ ‖z‖ → ker B s z ≤ s^3 := by
  obtain ⟨c,hc,hq⟩ := q_coercive hb
  let p := n + 3
  have hp : 0 < (p : ℝ) := by unfold p; positivity
  refine ⟨c * d^2 / p, by positivity, fun s hs hδ z hz => ?_⟩
  have hl : s * p ≤ q B z := ((le_div_iff₀ hp).mp hδ).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hz 2) hc.le).trans (hq z))
  have hs' : s⁻¹ ≤ q B z / s^2 / p := by
    field_simp
    linarith
  have h := hs'.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))
  rw [ker, neg_div, Real.exp_neg, div_le_iff₀ (pow_pos hs _), mul_comm (s^3),
    ← pow_add, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← inv_pow]
  have h' := pow_le_pow_left₀ (inv_pos.mpr hs).le h p
  rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hp.ne'] at h'
  exact h'

end Hessian.Approx
