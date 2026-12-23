import Hessian.Locality
import Hessian.Chain

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian.Quadratic
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

/-! Strict quadratic perturbations and volume detection on bounded
domains. The only Hessian measure input needed is the smooth graph. -/

def normSq (x : Point n) : ℝ := ∑ i, x i * x i
def q (a d : ℝ) (x : Point n) : ℝ := a * normSq x + d

theorem smooth_sq : ContDiff ℝ 2 (normSq (n := n)) := by
  unfold normSq
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

theorem smooth (a d : ℝ) : ContDiff ℝ 2 (q (n := n) a d) :=
  (contDiff_const.mul smooth_sq).add contDiff_const

theorem first_derivative (a d : ℝ) (x : Point n) (j : Fin n) :
    fderiv ℝ (q a d) x (Pi.single j 1) = (2*a) * x j := by
  have hd (i : Fin n) : DifferentiableAt ℝ (fun y : Point n => y i) x :=
    (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ).differentiableAt
  have hg (i : Fin n) :
      fderiv ℝ (fun y : Point n => y i * y i) x (Pi.single j 1) =
      if i = j then x i + x i else 0 := by
    have he : fderiv ℝ (fun y : Point n => y i) x (Pi.single j 1) =
        if i = j then 1 else 0 := by
      change fderiv ℝ (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ) x _ = _
      rw [ContinuousLinearMap.fderiv]
      exact Pi.single_apply _ _ _
    rw [fderiv_fun_mul (hd i) (hd i)]
    simp only [add_apply, smul_apply, smul_eq_mul, he]
    split <;> simp
  unfold q
  rw [fderiv_add_const, fderiv_const_mul (smooth_sq.differentiable (by norm_num) x)]
  unfold normSq
  rw [fderiv_fun_sum (A := fun i (y : Point n) => y i * y i)
    (fun i _ => (hd i).mul (hd i))]
  simp only [smul_apply, smul_eq_mul, sum_apply, hg]
  simp
  ring

theorem matrix (a d : ℝ) (x : Point n) :
    hessian (q a d) x = (2*a) • (1 : Mat n) := by
  ext i j
  have h := Chain.along_differential (u := q a d) ((smooth a d).contDiffAt (x := x))
    (Pi.single i 1) (Pi.single j 1)
  simp_rw [first_derivative] at h
  have ht : HasDerivAt (fun t : ℝ => (2*a) * ((x + t • (Pi.single i 1 : Point n)) j))
      ((2*a) * ((Pi.single i 1 : Point n) j)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : Point n) j)).const_add
      (x j)).const_mul (2*a)
  simp [hessian, h.unique ht, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem sigma_one (k n : ℕ) : sigma k (1 : Mat n) = (n.choose k : ℝ) := by
  have he (s : Finset (Fin n)) :
      (1 : Mat n).submatrix (fun i : s => i.val) (fun i : s => i.val) = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  simp [sigma, he, Finset.card_powersetCard]

theorem density (a d : ℝ) (x : Point n) :
    F k (q a d) x = (2*a)^k * (n.choose k : ℝ) := by
  rw [F, matrix, Chain.sigma_smul, sigma_one]

theorem cone {a : ℝ} (ha : 0 ≤ a) (d : ℝ) (x : Point n) :
    closedCone k (hessian (q a d) x) := by
  intro j _ _
  rw [matrix, Chain.sigma_smul, sigma_one]
  positivity

theorem supporting {a : ℝ} (ha : 0 ≤ a) (d : ℝ) (x y : Point n) :
    q a d x + ∑ i, 2*a*x i * (y i - x i) ≤ q a d y := by
  unfold q normSq
  rw [add_right_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_nonneg ha (sq_nonneg (y i - x i))]

theorem admissible (hΩ : IsOpen Ω) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    Phi k (liftField (fun x : Ω => q a d x.val)) := by
  refine ⟨(continuous_coe_real_ereal.comp ((smooth a d).continuous.comp
    continuous_subtype_val)).upperSemicontinuous, fun x => EReal.coe_ne_top _, ?_, ?_⟩
  · rintro U _ ⟨x, hx⟩
    exact ⟨x, hx, EReal.coe_ne_bot _⟩
  rintro x c p A hA ⟨hc, hloc⟩
  have he : q a d x.val = c := EReal.coe_eq_coe_iff.mp hc
  subst c
  apply (Locality.zero_admissible (k := k) hΩ).test x 0 (fun i => p i - 2*a*x.val i) A hA
  refine ⟨EReal.coe_zero.symm, ?_⟩
  filter_upwards [hloc] with y hy
  have h := (supporting ha d x.val y.val).trans (EReal.coe_le_coe_iff.mp hy)
  rw [EReal.coe_nonneg]
  simp only [zero_add, sub_mul, Finset.sum_sub_distrib]
  linarith

/-- The constant approximating sequence identifies the measure of the
quadratic. The density is the sum of its principal minors. -/
theorem measure_eq (hΩ : IsOpen Ω)
    (graph : ∀ {u}, Phi k u → HasHessian k u (M u)) {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    M (liftField (fun x : Ω => q a d x.val)) =
      ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) • dx Ω := by
  let _ := hΩ.locallyCompactSpace
  let _ := Locality.finite_dx hΩ
  let _ := IsFiniteMeasureOnCompacts.smul (dx Ω)
    (ENNReal.ofReal_ne_top (r := (2*a)^k * (n.choose k : ℝ)))
  have hu := graph (admissible hΩ ha d)
  have h := hu.weak (fun _ => q a d) (by
    constructor
    · intro K _
      simp [liftField]
    · intro K _
      exact Eventually.of_forall fun _ x _ => ⟨(smooth a d).contDiffAt, cone ha _ _⟩)
  simp only [smoothMeasure, density, withDensity_const] at h
  refine h.unique ?_ hu.radon (Locality.radon_of_compact _)
  exact ⟨fun _ _ => (limsup_const _).le, fun _ _ => (liminf_const _).ge⟩

theorem positive_constant (hk : k ≤ n) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal ((2*a)^k * (n.choose k : ℝ)) ≠ 0 := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem tests_of_graph (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hk : k ≤ n)
    (graph : ∀ {u}, Phi k u → HasHessian k u (M u)) :
    StrictTest k Ω M ∧ DetectsVolume M (admissibleTests k Ω) (dx Ω) := by
  obtain ⟨R, hR⟩ := hb.isCompact_closure.bddAbove_image smooth_sq.continuous.continuousOn
  let a := (|R| + 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hbound (x : Ω) : a * normSq x.val ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    · rw [mul_comm, ← div_eq_mul_inv]
      apply (div_le_iff₀ (show 0 < |R| + 1 by positivity)).mpr
      have hx : normSq x.val ≤ R := hR ⟨x.val, subset_closure x.property, rfl⟩
      linarith [le_abs_self R]
  constructor
  · refine ⟨fun x => q a (-2) x.val, admissible hΩ ha.le _, ?_, _,
      positive_constant hk ha, (measure_eq hΩ graph ha.le _).ge⟩
    intro x
    unfold q
    linarith [(hbound x).2]
  · refine ⟨fun x => q a (-1) x.val, ⟨admissible hΩ ha.le _, ?_⟩, _,
      positive_constant hk ha, (measure_eq hΩ graph ha.le _).ge⟩
    intro x
    unfold q
    exact ⟨by linarith [(hbound x).1], by linarith [(hbound x).2]⟩

theorem tests (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hk : k ≤ n)
    (C : Calculus k Ω M) :
    StrictTest k Ω M ∧ DetectsVolume M (admissibleTests k Ω) (dx Ω) :=
  tests_of_graph hΩ hb hk C.graph

end Hessian.Quadratic
