import Hessian.TW2Gradient

/-! # The diagonal of Theorem 4.3 needed for (5.15)
Only integer powers are needed. On l+q=k the mixed term in the integration
by parts estimate can be split pointwise without a choice of Hölder exponents.
-/
noncomputable section
open Set MeasureTheory
namespace TW2
variable {n k j m : ℕ} {U V : Set (Space n)} {u : FieldFn n}

lemma continuous_F (hU : IsOpen U) (h : ContDiffOn ℝ 2 u U) (l : ℕ) : ContinuousOn (F l u) U := by
  have h₁ := h.fderiv_of_isOpen (m := 1) hU le_rfl
  have h₂ := (h₁.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn
  have he (i j : Fin n) : Continuous (fun x : U => hess u x i j) :=
    ((h₂.clm_apply (continuousOn_const (c := basisVec i))).clm_apply
      (continuousOn_const (c := basisVec j))).domRestrict
  rw [continuousOn_iff_continuous_domRestrict]
  match l with
  | 0 => exact continuous_const
  | 1 => exact (continuous_matrix (f := fun x : U => hess u x) he).matrix_trace
  | l+2 =>
    change Continuous (fun x : U => ∑ S ∈ Finset.univ.powersetCard (l+2),
      ((hess u x).submatrix (fun i : S => i.val) (fun i : S => i.val)).det)
    apply continuous_finsetSum
    intro S _
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => he i.val j.val

lemma Interior.int {f : FieldFn n} (hV : Interior V U) (hf : ContinuousOn f U) :
    IntegrableOn f V volume :=
  ((hf.mono hV.inside).integrableOn_compact hV.compact).mono_set subset_closure

def energy (l q : ℕ) (W : Set (Space n)) (v : FieldFn n) : ℝ :=
  ∫ x in W, |v x| ^ q * F l v x

def mixed (l m : ℕ) (W : Set (Space n)) (v : FieldFn n) : ℝ :=
  ∫ x in W, |v x| ^ m * ‖fderiv ℝ v x‖ ^ 2 * F l v x

lemma split_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x ^ m * y ^ 2 ≤ x ^ (m+2) + y ^ (m+2) := by
  rcases le_total x y with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h m) (by positivity)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) (by positivity)

lemma mixed_bound (hU : IsOpen U) (hV : Interior V U) (hu : Input k U u) (hj : j ≤ k) (m : ℕ) :
    mixed j m V u ≤ energy j (m+2) V u + gradMass j (↑(m+2 : ℕ)) V u := by
  have hf := continuous_F hU hu.smooth.1 j
  have hv := hu.smooth.1.continuousOn.abs
  have hg := (hu.smooth.1.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm
  have hi := hV.int ((hv.pow (m+2)).mul hf)
  have hi' := hV.int ((hg.pow (m+2)).mul hf)
  unfold mixed energy gradMass
  simp only [Real.rpow_natCast]
  refine le_trans ?_ (integral_add hi hi').le
  apply setIntegral_mono_on (hV.int (((hv.pow m).mul (hg.pow 2)).mul hf))
    (hi.add hi') hV.isOpen.measurableSet
  intro x hx
  have hF : 0 ≤ F j u x := by
    cases j with
    | zero => exact zero_le_one
    | succ j => exact (hu.smooth.2 x (hV.sub hx)).2 _ (Nat.succ_pos _) hj
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (split_power (abs_nonneg _) (norm_nonneg _) _) hF

def EnergyBound (n k l q : ℕ) :=
  ∀ U V : Set (Space n), IsOpen U → Interior V U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Input k U u → energy l q V u ≤ C * size U u ^ k

structure EnergyInputs (n k : ℕ) : Prop where
  poincare : ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      energy 0 k V u ≤ D * (size U u ^ k + gradMass 0 k W u)
  parts : ∀ l m : ℕ, l+1+(m+1) = k →
    ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      energy (l+1) (m+1) V u ≤ D * (mixed l m W u + energy l (m+2) W u)

lemma diagonal_grad (hk : 1 ≤ k) (hn : k ≤ n) (G : GradientInputs n k)
    (h : j + (m+1) = k) (hU : IsOpen U) (hV : Interior V U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Input k U u → gradMass j (↑(m+1 : ℕ)) V u ≤ C * size U u ^ k := by
  have he : (j : ℝ) + ↑(m+1 : ℕ) = k := by exact_mod_cast h
  have hp : (0 : ℝ) < ↑(m+1 : ℕ) := by positivity
  have hr : GradRange n k j (↑(m+1 : ℕ)) := by
    refine ⟨hp.le, ?_⟩
    rw [show (k : ℝ) - j = ↑(m+1 : ℕ) by linarith]
    nlinarith [mul_pos hp (show (0 : ℝ) < k by exact_mod_cast hk)]
  obtain ⟨C,hC,hc⟩ := theorem4_1 hk hn G (by omega : j < k) hr U V hU hV
  exact ⟨C,hC,fun v hv => by simpa only [he,Real.rpow_natCast] using hc v hv⟩

lemma energy_diagonal (hk : 1 ≤ k) (hn : k ≤ n) (G : GradientInputs n k)
    (H : EnergyInputs n k) (h : j + (m+1) = k) : EnergyBound n k j (m+1) := by
  induction j generalizing m with
  | zero =>
    intro U V hU hV
    obtain ⟨W,D,hW,hD,hd⟩ := H.poincare U V hU hV
    obtain ⟨A,hA,ha⟩ := diagonal_grad hk hn G h hU hW
    rw [zero_add] at h
    rw [h] at ha ⊢
    refine ⟨D * (1+A), by positivity, fun v hv => (hd v hv).trans ?_⟩
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (ha v hv) _) hD
  | succ j ih =>
    intro U V hU hV
    obtain ⟨W,D,hW,hD,hd⟩ := H.parts j m h U V hU hV
    have he : j + (m+1+1) = k := by omega
    obtain ⟨A,hA,ha⟩ := diagonal_grad hk hn G he hU hW
    obtain ⟨B,hB,hb⟩ := ih he U W hU hW
    refine ⟨D * (B+A+B), by positivity, fun v hv => (hd v hv).trans ?_⟩
    rw [mul_assoc, add_mul, add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hb v hv)) hD
    exact (mixed_bound hU hW hv (by omega : j ≤ k) m).trans (add_le_add (hb v hv) (ha v hv))

theorem theorem4_3_needed (hk : 1 ≤ k) (hn : k ≤ n) (G : GradientInputs n k)
    (H : EnergyInputs n k) : EnergyBound n k (k-1) 1 :=
  energy_diagonal (m := 0) hk hn G H (by omega)

end TW2
