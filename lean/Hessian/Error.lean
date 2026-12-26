import Hessian.Matrix
import Hessian.Descent

/-!
# The spectral error in Lemma 3.3

The index k in the cubic estimate is j - 2.  The dimension is n = 1 + card ι.
As in Hessian.Descent, the error density is divided by d = n - j.  We work
with the matrix B = DT_j(A)[p ⊗ p] / |Z| and its actual largest eigenvalue.
-/

open Matrix MeasureTheory Filter Hessian.MatrixPart Hessian.Descent
namespace Hessian.Error

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sigma_nonneg {A : Matrix ι ι ℝ} {j : ℕ}
    (h : A ∈ closure {B | cone j B}) (i : ℕ) (hi : i ≤ j) : 0 ≤ sigma A i :=
  closure_minimal (s := {B | cone j B}) (t := {B | 0 ≤ sigma B i}) (fun _ hb => (hb.2 i hi).le)
    (isClosed_le continuous_const (MatrixPart.continuous_sigma _)) h

theorem energy_num_nonneg {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (j : ℕ) (h : A ∈ closure {B | cone (j+1) B}) : 0 ≤ newtonForm A p j := by
  refine closure_minimal (s := {B | cone (j+1) B}) (t := {B | 0 ≤ newtonForm B p j}) ?_
    (isClosed_le continuous_const (continuous_newtonForm p j)) h
  intro B hb
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted B p hb.1
  change 0 ≤ newtonForm B p j
  rw [← rotate_form hU, hp, he, newtonForm_arrow]
  exact mul_nonneg (sq_nonneg r) (restriction a b x Finset.univ j (arrow_cone hb hU he)).le

theorem rayleigh_le [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian)
    {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) : w ⬝ᵥ (M *ᵥ w) ≤ largestEigenvalue hm := by
  let U := (hm.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
  have hu : Uᵀ * U = 1 := by
    simpa only [U, Matrix.transpose_transpose, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hm.eigenvectorUnitary
  have hm' : M = Uᵀ * diagonal hm.eigenvalues * U := by
    have h := hm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    unfold U
    rw [Matrix.transpose_transpose]
    exact h
  calc
    _ = ∑ i, (U *ᵥ w) i ^ 2 * hm.eigenvalues i := by
      exact (congrArg (fun N => w ⬝ᵥ (N *ᵥ w)) hm').trans (conjugate_diagonal _ _ _)
    _ ≤ ∑ i, (U *ᵥ w) i ^ 2 * largestEigenvalue hm := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hi))
        (sq_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hw' := (rotate_dot hu w).trans hw
      unfold dotProduct at hw'
      simp only [sq, hw', one_mul]

theorem largest_scale [Nonempty ι] {M : Matrix ι ι ℝ} (hm : M.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) :
    largestEigenvalue (hm.smul (k := s) (star_trivial s)) = s * largestEigenvalue hm := by
  let hB := hm.smul (k := s) (star_trivial s)
  apply le_antisymm
  · obtain ⟨w,hw,he⟩ := largestEigenvalue_attained hB
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at he
    exact he.ge.trans (mul_le_mul_of_nonneg_left (rayleigh_le hm hw) hs)
  · obtain ⟨w,hw,he⟩ := largestEigenvalue_attained hm
    have h := rayleigh_le hB hw
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, he] at h
    exact h

/-- Energy of order j, with z the negative sum of the approximants' values. -/
noncomputable def energy (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  newtonForm A p j / |z|

/-- The matrix field Xₘ in (3.12), evaluated at a point. -/
noncomputable def scaled (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) :=
  |z|⁻¹ • dTensor A p j

theorem scaled_hermitian (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) :
    (scaled A p z j).IsHermitian :=
  (dTensor_hermitian A p j).smul (star_trivial _)

/-- d = n - j as a real number. -/
noncomputable def gap (ι : Type*) [Fintype ι] (j : ℕ) : ℝ := (Fintype.card ι : ℝ) - j

/-- The error in (3.13) divided by n − j for the radial comparison. -/
noncomputable def error [Nonempty ι] (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  max (largestEigenvalue (scaled_hermitian A p z j) - (scaled A p z j).trace / gap ι j) 0 /
    gap ι j

/-- The unscaled mixed gradient density in (3.18). -/
noncomputable def weight (A : Matrix ι ι ℝ) (p : ι → ℝ) (k : ℕ) :=
  (p ⬝ᵥ p) * (sigma A k + sigma A (k+1))

omit [DecidableEq ι] in
theorem gap_ge_one {j : ℕ} (hj : j < Fintype.card ι) :
    1 ≤ gap ι j := by
  unfold gap
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast hj

/-- The trace identity in (3.14), with j = k + 1. -/
theorem scaled_trace {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (p : Unit ⊕ ι → ℝ) (z : ℝ) (k : ℕ) :
    (scaled A p z (k+1)).trace = gap (Unit ⊕ ι) (k+1) * energy A p z k := by
  rw [scaled, Matrix.trace_smul, dTensor_trace_eq hs, trace_identity A p hs,
    energy, gap, smul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  ring

theorem error_expand [Nonempty ι] (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) :
    error A p z j = max (largestEigenvalue (dTensor_hermitian A p j) -
      (dTensor A p j).trace / gap ι j) 0 / (|z| * gap ι j) := by
  unfold error scaled
  rw [largest_scale (dTensor_hermitian A p j) (inv_nonneg.mpr (abs_nonneg z)), Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc, ← mul_sub, ← mul_zero |z|⁻¹,
    ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (abs_nonneg z)), ← div_eq_inv_mul, mul_zero, div_div]


theorem scale_cube {C q f W s c d L : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hd : 1 ≤ d) (hc : 0 < c) (hL : 0 ≤ L) (hs : 0 < s)
    (hlevel : L * c ^ 2 ≤ s ^ 2) (hf : f ^ 3 ≤ C * W ^ 2 * q) :
    L * (f / (s * d)) ^ 3 ≤ q / s * (Real.sqrt C / c * W) ^ 2 := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have h3 : 1 ≤ d ^ 3 := one_le_pow₀ hd
  have hb := mul_le_mul_of_nonneg_right hlevel (mul_nonneg (mul_nonneg hC.le (sq_nonneg W)) hq)
  have hstep := mul_le_mul_of_nonneg_left hf (mul_nonneg hL (sq_nonneg c))
  have hlast := le_mul_of_one_le_right
    (show 0 ≤ s ^ 2 * (C * W ^ 2 * q) by positivity) h3
  rw [mul_pow (_ / c), div_pow (Real.sqrt C), Real.sq_sqrt hC.le]
  field_simp
  linarith only [hb, hstep, hlast]

/-- Uniform multiplier for the auxiliary density b. -/
noncomputable def factor (k : ℕ) (c : ℝ) := Real.sqrt (cubicConstant k) / c

omit [DecidableEq ι] in
theorem gap_index {k : ℕ} (hk : k+1 < Fintype.card ι) :
    k+2 < Fintype.card (Unit ⊕ ι) := by
  rw [Fintype.card_sum, Fintype.card_unit]
  omega

theorem weight_nonneg {A : Matrix ι ι ℝ} (p : ι → ℝ) (k : ℕ)
    (h : A ∈ closure {B | cone (k+3) B}) : 0 ≤ weight A p k :=
  mul_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
    (add_nonneg (sigma_nonneg h _ (by omega)) (sigma_nonneg h _ (by omega)))

theorem energy_nonneg {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (z : ℝ) (j : ℕ) (h : A ∈ closure {B | cone (j+1) B}) :
    0 ≤ energy A p z j := div_nonneg (energy_num_nonneg p j h) (abs_nonneg z)

theorem error_nonneg [Nonempty ι] (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ)
    (j : ℕ) (hj : j < Fintype.card ι) : 0 ≤ error A p z j :=
  div_nonneg (le_max_right _ _) (zero_le_one.trans (gap_ge_one hj))

variable [Nonempty ι]

/-- Scale (2.8), retaining the factor L on the left. -/
theorem weighted_cubic {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (k : ℕ) (hk : k+1 < Fintype.card ι) (h : A ∈ closure {B | cone (k+3) B})
    {z c L : ℝ} (hz : 0 < |z|) (hc : 0 < c) (hL : 0 ≤ L) (hl : L * c ^ 2 ≤ |z| ^ 2) :
    L * error A p z (k+2) ^ 3 ≤
      energy A p z (k+2) * (factor k c * weight A p k) ^ 2 := by
  rw [error_expand]
  apply scale_cube (cubicConstant_pos k) (energy_num_nonneg p _ h)
    (gap_ge_one (gap_index hk)) hc hL hz hl
  have he := dTensor_cubic p k hk h
  rw [tensor_form (closure_symmetric h)] at he
  have hgap : gap (Unit ⊕ ι) (k+2) = (Fintype.card (Unit ⊕ ι) : ℝ) - ((k : ℝ)+2) := by
    unfold gap
    push_cast
    rfl
  rw [hgap]
  apply he.trans
  have hp : sigma A k * sigma A (k+1) ≤ (sigma A k + sigma A (k+1)) ^ 2 := by
    nlinarith only [sq_nonneg (sigma A k), sq_nonneg (sigma A (k+1)),
      sq_nonneg (sigma A k + sigma A (k+1))]
  unfold weight
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (energy_num_nonneg p _ h)
  rw [mul_assoc _ (sigma A k), ← mul_assoc (cubicConstant k)]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (cubicConstant_pos k).le (sq_nonneg _))


/-- Pointwise hypotheses of ProductBound, including the high-level bound. -/
theorem pointwise {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (k : ℕ) (hk : k+1 < Fintype.card ι) (h : A ∈ closure {B | cone (k+3) B})
    {z c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hz : c ≤ |z|) :
    error A p z (k+2) ^ 3 ≤ energy A p z (k+2) * (factor k c * weight A p k) ^ 2 ∧
    ∀ L ≥ (1 : ℝ), z < -L → L * error A p z (k+2) ^ 3 ≤
      energy A p z (k+2) * (factor k c * weight A p k) ^ 2 := by
  constructor
  · have h1 : 1 * c ^ 2 ≤ |z| ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ hc.le hz _
    simpa only [one_mul] using weighted_cubic p k hk h (hc.trans_le hz) hc zero_le_one h1
  intro L hL hlt
  apply weighted_cubic p k hk h (hc.trans_le hz) hc (zero_le_one.trans hL)
  have ha : L ≤ |z| := by linarith only [hlt, neg_le_abs z]
  have hc' : c ^ 2 ≤ |z| := by
    apply le_trans _ hz
    rw [sq]
    exact mul_le_of_le_one_right hc.le hc1
  rw [sq |z|]
  exact mul_le_mul ha hc' (sq_nonneg c) (abs_nonneg z)

theorem factor_pos (k : ℕ) {c : ℝ} (hc : 0 < c) : 0 < factor k c :=
  div_pos (Real.sqrt_pos.mpr (cubicConstant_pos k)) hc

section Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ProductBound for the spectral part of a descent step.
The required analytic inputs are a uniform integral bound on the energy,
the mixed gradient bound of (3.18), and measurability of the error. -/
theorem spectralProductBound
    (A : ℕ → X → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p : ℕ → X → Unit ⊕ ι → ℝ)
    (Z : ℕ → X → ℝ) (k : ℕ) (hk : k+1 < Fintype.card ι)
    (h : ∀ m, ∀ᵐ x ∂μ, A m x ∈ closure {B | cone (k+3) B})
    {c : ℝ} (hc : 0 < c) (hz : ∀ m, ∀ᵐ x ∂μ, c ≤ |Z m x|)
    {C : ℝ} (ha : ∀ m, Integrable (fun x => energy (A m x) (p m x) (Z m x) (k+2)) μ ∧
        (∫ x, energy (A m x) (p m x) (Z m x) (k+2) ∂μ) ≤ C)
    (hb : ∀ m, Integrable (fun x => weight (A m x) (p m x) k) μ ∧
        (∫ x, weight (A m x) (p m x) k ∂μ) ≤ C)
    (hf : ∀ m, AEStronglyMeasurable (fun x => error (A m x) (p m x) (Z m x) (k+2)) μ) :
    ProductBound 2 μ (fun L m => {x | -L ≤ Z m x})
      (fun m x => energy (A m x) (p m x) (Z m x) (k+2))
      (fun m x => error (A m x) (p m x) (Z m x) (k+2)) := by
  let γ := min c 1
  have hγ : 0 < γ := lt_min hc zero_lt_one
  have hγ' : γ ≤ 1 := min_le_right _ _
  let K := factor k γ
  have hK : 0 < K := factor_pos k hγ
  refine ⟨max 1 (max C (K*C)), le_max_left _ _, ?_⟩
  intro m
  let a := fun x => energy (A m x) (p m x) (Z m x) (k+2)
  let b := fun x => K * weight (A m x) (p m x) k
  let f := fun x => error (A m x) (p m x) (Z m x) (k+2)
  have ha0 : 0 ≤ᵐ[μ] a := by
    filter_upwards [h m] with x hx
    exact energy_nonneg _ _ (k+2) hx
  have hb0 : 0 ≤ᵐ[μ] b := by
    filter_upwards [h m] with x hx
    exact mul_nonneg hK.le (weight_nonneg _ _ hx)
  have hf0 : 0 ≤ᵐ[μ] f :=
    Eventually.of_forall (fun x => error_nonneg _ _ _ _ (gap_index hk))
  have hbound : ∀ᵐ x ∂μ, f x ^ 3 ≤ a x * b x ^ 2 := by
    filter_upwards [h m, hz m] with x hx hx'
    exact (pointwise _ _ hk hx hγ hγ' ((min_le_left c 1).trans hx')).1
  have hbi : Integrable b μ := (hb m).1.const_mul K
  have hfi : Integrable f μ := by
    apply ((ha m).1.add hbi).mono' (hf m)
    filter_upwards [hbound, ha0, hb0, hf0] with x hx h1 h2 h3
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from h3)]
    change f x ≤ a x + b x
    simpa only [one_pow, one_mul] using pointwiseYoung (q := 2) h1 h2 zero_le_one hx
  refine ⟨b, (ha m).1, hbi, hfi, ha0, hb0, hf0, (ha m).2.trans
    ((le_max_left _ _).trans (le_max_right _ _)), ?_, hbound, ?_⟩
  · unfold b
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hb m).2 hK.le).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  intro L hL
  filter_upwards [h m, hz m] with x hx hx' hnot
  exact (pointwise _ _ hk hx hγ hγ' ((min_le_left c 1).trans hx')).2 L hL (lt_of_not_ge hnot)

end Integral

section ContinuousData
variable {X : Type*} [TopologicalSpace X]

/-- Continuity of the largest eigenvalue, via the compact unit sphere. -/
theorem continuous_largest {M : X → Matrix ι ι ℝ} (hm : ∀ x, (M x).IsHermitian)
    (hM : Continuous M) : Continuous (fun x => largestEigenvalue (hm x)) := by
  let K := {w : ι → ℝ | w ⬝ᵥ w = 1}
  let F := fun x (w : ι → ℝ) => w ⬝ᵥ (M x *ᵥ w)
  have hK : IsCompact K := by
    have hc : IsClosed K := isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
    apply (isCompact_Icc (a := fun _ : ι => (-1 : ℝ)) (b := fun _ : ι => (1 : ℝ))).of_isClosed_subset hc
    intro w hw
    have hbound (i : ι) : w i * w i ≤ 1 := by
      calc
        _ ≤ w ⬝ᵥ w := Finset.single_le_sum (f := fun l => w l * w l)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
        _ = _ := hw
    exact ⟨fun i => show -1 ≤ w i by nlinarith [hbound i],
      fun i => show w i ≤ 1 by nlinarith [hbound i]⟩
  have hF : Continuous (Function.uncurry F) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have he (x : X) : sSup (F x '' K) = largestEigenvalue (hm x) := by
    apply IsGreatest.csSup_eq
    obtain ⟨w, hw, hw'⟩ := largestEigenvalue_attained (hm x)
    refine ⟨⟨w, hw, hw'⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact rayleigh_le (hm x) hv
  have h := hK.continuous_sSup (f := F) hF
  simp_rw [he] at h
  exact h

theorem continuous_error {A : X → Matrix ι ι ℝ} {p : X → ι → ℝ} {Z : X → ℝ}
    (ha : Continuous A) (hp : Continuous p) (hz : Continuous Z) (hz0 : ∀ x, Z x ≠ 0)
    (j : ℕ) : Continuous (fun x => error (A x) (p x) (Z x) j) := by
  have hlin (w : ι → ℝ) : Continuous (fun x => linearized (A x) (p x) w j) := by
    simp_rw [linearized_eq]
    exact ((continuous_newtonForm w j).comp (ha.add (hp.matrix_vecMulVec hp))).sub
      ((continuous_newtonForm w j).comp ha)
  have hD : Continuous (fun x => dTensor (A x) (p x) j) := by
    apply continuous_matrix
    intro i l
    simp only [dTensor_polar, polar, Matrix.of_apply]
    exact (((hlin _).sub (hlin _)).sub (hlin _)).div_const _
  have hB : Continuous (fun x => scaled (A x) (p x) (Z x) j) :=
    (hz.abs.inv₀ (fun x => abs_ne_zero.mpr (hz0 x))).smul hD
  have hm := continuous_largest (fun x => scaled_hermitian (A x) (p x) (Z x) j) hB
  exact ((hm.sub (hB.matrix_trace.div_const _)).max continuous_const).div_const _

end ContinuousData

/-- The estimate for the radial component of B, with d = n-j. -/
theorem radial_upper {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (p w : Unit ⊕ ι → ℝ) (z : ℝ) (k : ℕ) (hk : k < Fintype.card ι) (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ (scaled A p z (k+1) *ᵥ w) ≤ energy A p z k +
      gap (Unit ⊕ ι) (k+1) * error A p z (k+1) := by
  have hdim : k+1 < Fintype.card (Unit ⊕ ι) := by rw [Fintype.card_sum, Fintype.card_unit]; omega
  have hg := (zero_lt_one.trans_le (gap_ge_one hdim)).ne'
  rw [error, scaled_trace hs, mul_div_cancel_left₀ _ hg, mul_div_cancel₀ _ hg]
  apply (rayleigh_le (scaled_hermitian _ _ _ _) hw).trans
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

/-- At order one there is no spectral error. -/
theorem error_first {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (hs : Aᵀ = A) (p : Unit ⊕ ι → ℝ) (z : ℝ) : error A p z 1 = 0 := by
  obtain ⟨w, hw, he⟩ := largestEigenvalue_attained (dTensor_hermitian A p 1)
  have htr : (dTensor A p 1).trace / gap (Unit ⊕ ι) 1 = newtonForm A p 0 := by
    rw [dTensor_trace_eq hs]
    simpa [gap] using normalize_trace hs p 0 Fintype.card_pos
  rw [error_expand, htr, ← he, dTensor_form hs, max_eq_right
    (sub_nonpos.mpr (first_order A p w hs hw)), zero_div]

section Compact
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [Nonempty ι] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_energy {A : X → Matrix ι ι ℝ} {p : X → ι → ℝ} {Z : X → ℝ}
    (ha : Continuous A) (hp : Continuous p) (hz : Continuous Z) (hz0 : ∀ x, Z x ≠ 0)
    (j : ℕ) : Continuous (fun x => energy (A x) (p x) (Z x) j) := by
  simp_rw [energy, newtonForm_eq]
  exact (((MatrixPart.continuous_sigma _).comp (ha.add (hp.matrix_vecMulVec hp))).sub
    ((MatrixPart.continuous_sigma _).comp ha)).div hz.abs (fun x => abs_ne_zero.mpr (hz0 x))

omit [Nonempty ι] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_weight {A : X → Matrix ι ι ℝ} {p : X → ι → ℝ}
    (ha : Continuous A) (hp : Continuous p) (j : ℕ) :
    Continuous (fun x => weight (A x) (p x) j) :=
  (hp.dotProduct hp).mul (((MatrixPart.continuous_sigma _).comp ha).add ((MatrixPart.continuous_sigma _).comp ha))

/-- The spectral hypothesis of integralDescent for continuous data on a
nonempty compact set. The two bounds ha and hb are on the energy
integral and the mixed gradients of (3.18). -/
theorem spectral_compact [T2Space X]
    (A : ℕ → X → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p : ℕ → X → Unit ⊕ ι → ℝ)
    (Z : ℕ → X → ℝ) (k : ℕ) (hk : k+1 < Fintype.card ι)
    {K : Set X} (hK : IsCompact K) (hm : MeasurableSet K) (hne : K.Nonempty)
    (haC : ∀ m, Continuous (A m)) (hpC : ∀ m, Continuous (p m)) (hzC : ∀ m, Continuous (Z m))
    (hz : ∀ m x, Z m x < 0) (hanti : Antitone Z)
    (h : ∀ m x, A m x ∈ closure {B | cone (k+3) B})
    {C₁ C₂ : ℝ}
    (ha : ∀ m, (∫ x in K, energy (A m x) (p m x) (Z m x) (k+2) ∂μ) ≤ C₁)
    (hb : ∀ m, (∫ x in K, weight (A m x) (p m x) k ∂μ) ≤ C₂) :
    ProductBound 2 (μ.restrict K) (fun L m => {x | -L ≤ Z m x})
      (fun m x => energy (A m x) (p m x) (Z m x) (k+2))
      (fun m x => error (A m x) (p m x) (Z m x) (k+2)) := by
  obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn hne (hzC 0).continuousOn
  refine spectralProductBound A p Z k hk (fun m => Eventually.of_forall (h m))
    (neg_pos.mpr (hz 0 y)) ?_ (C := max C₁ C₂) ?_ ?_ ?_
  · intro m
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (neg_le_neg ((hanti (Nat.zero_le m) x).trans (hy hx))).trans (neg_le_abs _)
  · intro m
    exact ⟨(continuous_energy (haC m) (hpC m) (hzC m) (fun x => (hz m x).ne) _).continuousOn.integrableOn_compact hK,
      (ha m).trans (le_max_left _ _)⟩
  · intro m
    exact ⟨(continuous_weight (haC m) (hpC m) _).continuousOn.integrableOn_compact hK,
      (hb m).trans (le_max_right _ _)⟩
  · intro m
    exact (continuous_error (haC m) (hpC m) (hzC m) (fun x => (hz m x).ne) _).aestronglyMeasurable


/-- At j = 1 the spectral product estimate needs no mixed gradient estimate. -/
theorem spectral_first_compact [T2Space X]
    (A : ℕ → X → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p : ℕ → X → Unit ⊕ ι → ℝ)
    (Z : ℕ → X → ℝ) {K : Set X} (hK : IsCompact K)
    (haC : ∀ m, Continuous (A m)) (hpC : ∀ m, Continuous (p m)) (hzC : ∀ m, Continuous (Z m))
    (hz : ∀ m x, Z m x < 0)
    (h : ∀ m x, A m x ∈ closure {B | cone 2 B}) {C : ℝ}
    (ha : ∀ m, (∫ x in K, energy (A m x) (p m x) (Z m x) 1 ∂μ) ≤ C) :
    ProductBound 2 (μ.restrict K) (fun L m => {x | -L ≤ Z m x})
      (fun m x => energy (A m x) (p m x) (Z m x) 1)
      (fun m x => error (A m x) (p m x) (Z m x) 1) := by
  have he (m : ℕ) (x : X) := error_first (closure_symmetric (h m x)) (p m x) (Z m x)
  simp_rw [he]
  have hc : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro m
  refine ⟨fun _ => 0, (continuous_energy (haC m) (hpC m) (hzC m) (fun x => (hz m x).ne) 1).continuousOn.integrableOn_compact hK,
    integrable_zero _ _ _, integrable_zero _ _ _, ?_, Eventually.of_forall (fun _ => le_rfl), Eventually.of_forall (fun _ => le_rfl), (ha m).trans
      (le_max_right _ _), ?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun x => energy_nonneg _ _ 1 (h m x))
  · rw [integral_zero]; exact hc
  · simp
  · simp

end Compact
end Hessian.Error
