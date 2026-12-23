import Hessian.EstGap
import Hessian.EstBalls

/-! Uniform integral bounds for the common Hessian weight used in comparison. -/
open MeasureTheory Set
noncomputable section
namespace TW2

variable {n k j : ℕ} {U W : Set (Space n)} {u v : FieldFn n} {q : ℝ}

private theorem input_add (hu : Input k U u) (hv : Input k U v)
    (hU : IsOpen U) (hkn : k ≤ n) : Input k U (u+v) :=
  ⟨hu.smooth.add hv.smooth hU hkn, fun x hx => add_nonpos (hu.nonpos x hx) (hv.nonpos x hx),
    hu.finite.add hv.finite⟩

private theorem size_sum_le (hu : Input k U u) (hv : Input k U v) :
    size U (u+v) ≤ size U u + size U v := by
  unfold size
  rw [← integral_add hu.finite.abs hv.finite.abs]
  exact integral_mono (hu.finite.add hv.finite).abs (hu.finite.abs.add hv.finite.abs)
    (fun x => abs_add_le _ _)

private theorem three_powers {d a b c : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : d ≤ a + (b+c)) :
    d^q ≤ (3 : ℝ)^q * (a^q + (b^q+c^q)) := by
  let m := max a (max b c)
  have ha' : a ≤ m := le_max_left _ _
  have hb' : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : d ≤ 3*m := by linarith
  refine (Real.rpow_le_rpow hd hm hq).trans ?_
  rw [Real.mul_rpow (by norm_num) (ha.trans ha')]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold m
  rw [Real.rpow_max ha (hb.trans (le_max_left _ _)) hq, Real.rpow_max hb hc hq]
  have haq := Real.rpow_nonneg ha q
  have hbq := Real.rpow_nonneg hb q
  have hcq := Real.rpow_nonneg hc q
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private def gradTerm (j : ℕ) (q : ℝ) (u : FieldFn n) (x : Space n) :=
  ‖fderiv ℝ u x‖ ^ q * F j u x

/-- Write D(u−v) as D(s+u)−D(s+v), where s=u+v, so both new functions
are admissible and their Hessian densities dominate that of s. -/
private theorem speed_bound (hkn : k ≤ n) (hj : j ≤ k) (hq : 0 ≤ q)
    (hU : IsOpen U) (hu : Input k U u) (hv : Input k U v) {x : Space n} (hx : x ∈ U) :
    speed u v x ^ q * F j (u+v) x ≤ (3 : ℝ)^q *
      (gradTerm j q (u+v) x + (gradTerm j q (u+v+u) x + gradTerm j q (u+v+v) x)) := by
  let s := u + v
  have hs : SmoothK k U s := hu.smooth.add hv.smooth hU hkn
  have hd {g : FieldFn n} (hg : SmoothK k U g) : DifferentiableAt ℝ g x :=
    (hg.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hspeed : speed u v x ≤ ‖fderiv ℝ s x‖ +
      (‖fderiv ℝ (s+u) x‖ + ‖fderiv ℝ (s+v) x‖) := by
    have he : fderiv ℝ (u-v) x = fderiv ℝ (s+u) x - fderiv ℝ (s+v) x := by
      rw [← fderiv_sub (hd (hs.add hu.smooth hU hkn)) (hd (hs.add hv.smooth hU hkn)),
        add_sub_add_left_eq_sub]
    unfold speed
    rw [he]
    exact add_le_add le_rfl (norm_sub_le _ _)
  have hpow := three_powers hq (speed_nonneg u v x) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hspeed
  refine (mul_le_mul_of_nonneg_right hpow (F_nonneg_smooth hs hx hj)).trans ?_
  rw [mul_assoc, add_mul, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (F_le_add hkn hj hU hs hu.smooth hx)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_le_mul_of_nonneg_left (F_le_add hkn hj hU hs hv.smooth hx)
      (Real.rpow_nonneg (norm_nonneg _) _)))

private theorem budget_le (hkn : k ≤ n) (hj : j ≤ k) (hq : 0 < q)
    (hU : IsOpen U) (hW : Interior W U) (hu : Input k U u) (hv : Input k U v) :
    (∫ x in W, budget j q u v x) ≤
      mass (j+1) W (u+v) + mass j W (u+v) + energy j 2 W (u+v) +
      (3 : ℝ)^q * (gradMass j q W (u+v) +
        (gradMass j q W (u+v+u) + gradMass j q W (u+v+v))) := by
  let s := u+v
  have hs : SmoothK k U s := hu.smooth.add hv.smooth hU hkn
  have h₁ := hW.int (continuous_F hU hs.1 (j+1))
  have h₂ := hW.int (continuous_F hU hs.1 j)
  have h₁₂ : IntegrableOn (fun x => F (j+1) s x + F j s x) W volume := h₁.add h₂
  have h₃ : IntegrableOn (fun x => |s x|^2 * F j s x) W volume := hW.int ((hs.1.continuousOn.abs.pow 2).mul (continuous_F hU hs.1 j))
  have hg {g : FieldFn n} (h : SmoothK k U g) : IntegrableOn (gradTerm j q g) W volume := by
    have hg' := (h.1.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm
    exact hW.int ((hg'.rpow_const (fun _ _ => Or.inr hq.le)).mul (continuous_F hU h.1 j))
  have h₄ := hg hs
  have h₅ := hg (hs.add hu.smooth hU hkn)
  have h₆ := hg (hs.add hv.smooth hU hkn)
  have h₅₆ : IntegrableOn (fun x => gradTerm j q (s+u) x + gradTerm j q (s+v) x) W volume :=
    h₅.add h₆
  have h₇ : IntegrableOn (fun x => gradTerm j q s x +
      (gradTerm j q (s+u) x + gradTerm j q (s+v) x)) W volume :=
    h₄.add (h₅.add h₆)
  let H := fun x => F (j+1) s x + F j s x + |s x|^2 * F j s x
  let G := fun x => (3 : ℝ)^q * (gradTerm j q s x +
    (gradTerm j q (s+u) x + gradTerm j q (s+v) x))
  have hH : IntegrableOn H W volume := (h₁.add h₂).add h₃
  have hG : IntegrableOn G W volume := h₇.const_mul _
  calc
    _ ≤ ∫ x in W, H x + G x := by
      apply setIntegral_mono_on (hW.int (budget_cont hU hu.smooth.1 hv.smooth.1 j hq))
        (hH.add hG) hW.isOpen.measurableSet
      intro x hx
      have hx' := hW.sub hx
      have hf : 0 ≤ F j (u+v) x := F_nonneg_smooth hs hx' hj
      have hsq : (u x - v x)^2 ≤ |(u+v) x|^2 := by
        rw [sq_abs, Pi.add_apply]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (hu.nonpos x hx') (hv.nonpos x hx')]
      have ht : speed u v x ^ q * F j (u+v) x ≤ G x :=
        speed_bound hkn hj hq.le hU hu hv hx'
      change budget j q u v x ≤ H x + G x
      dsimp only [budget, H, s]
      linarith only [ht, mul_le_mul_of_nonneg_right hsq hf]
    _ = _ := by
      rw [integral_add hH hG]
      unfold H G
      rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul,
        integral_add h₄ h₅₆, integral_add h₅ h₆]
      rfl

/-- Choose the gradient exponent at order j + 2. The constants are uniform
for both functions in the prescribed L¹ ball. -/
theorem budget_bound (hkn : k ≤ n) (hj : j+2 ≤ k) (hU : IsOpen U) (hW : Interior W U)
    (M : ℝ) :
    ∃ q B : ℝ, 2 < q ∧ 0 ≤ B ∧ ∀ u v, Input k U u → Input k U v →
      size U u ≤ M → size U v ≤ M → (∫ x in W, budget j q u v x) ≤ B := by
  have hjn := hj.trans hkn
  have hj2 : 2 ≤ j+2 := by omega
  obtain ⟨q,hq,hr⟩ := exists_gradient_exponent hj2 hjn
  rw [Nat.add_sub_cancel] at hr
  have hm : MassBound n j := by
    by_cases hz : j = 0
    · subst j; exact mass_zero
    · exact mass_bound (by omega) (by omega)
  obtain ⟨A,hA,h₀⟩ := hm U W hU hW
  obtain ⟨B,hB,h₁⟩ := mass_bound (show 1 ≤ j+1 by omega)
    (show j+1 ≤ n by omega) U W hU hW
  obtain ⟨C,hC,h₂⟩ := energy_bound hj2 hjn (j := j) (m := 1) rfl U W hU hW
  obtain ⟨D,hD,h₃⟩ := gradient_bound hj2 hjn (show j < j+2 by omega) hr U W hU hW
  let L := 3 * |M|
  have hL : 0 ≤ L := by unfold L; positivity
  let P := D * L^((j : ℝ) + q)
  have hP : 0 ≤ P := mul_nonneg hD (Real.rpow_nonneg hL _)
  have grad {f : FieldFn n} (hf : Input k U f) (hle : size U f ≤ L) :
      gradMass j q W f ≤ P :=
    (h₃ _ (hf.lower hj)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (size_nonneg _ _) hle (add_nonneg (Nat.cast_nonneg _) hr.1)) hD)
  refine ⟨q, B*L^(j+1) + A*L^j + C*L^(j+2) + (3:ℝ)^q * (P + (P+P)), hq, by positivity, ?_⟩
  intro u v hu hv huM hvM
  have hs := input_add hu hv hU hkn
  have hsu := input_add hs hu hU hkn
  have hsv := input_add hs hv hU hkn
  have hsum := size_sum_le hu hv
  have hsL : size U (u+v) ≤ L := by
    unfold L
    linarith only [hsum, huM, hvM, le_abs_self M, abs_nonneg M]
  have hsuL : size U (u+v+u) ≤ L := by
    unfold L
    linarith only [size_sum_le hs hu, hsum, huM, hvM, le_abs_self M]
  have hsvL : size U (u+v+v) ≤ L := by
    unfold L
    linarith only [size_sum_le hs hv, hsum, huM, hvM, le_abs_self M]
  have hpow (m : ℕ) := pow_le_pow_left₀ (size_nonneg _ _) hsL m
  refine (budget_le hkn (by omega : j ≤ k) (by linarith : 0 < q) hU hW hu hv).trans ?_
  exact add_le_add (add_le_add (add_le_add
    ((h₁ _ (hs.lower (by omega))).trans (mul_le_mul_of_nonneg_left (hpow _) hB))
    ((h₀ _ (hs.lower (by omega))).trans (mul_le_mul_of_nonneg_left (hpow _) hA)))
    ((h₂ _ (hs.lower hj)).trans (mul_le_mul_of_nonneg_left (hpow _) hC)))
    (mul_le_mul_of_nonneg_left (add_le_add (grad hs hsL)
      (add_le_add (grad hsu hsuL) (grad hsv hsvL))) (by positivity))

end TW2
