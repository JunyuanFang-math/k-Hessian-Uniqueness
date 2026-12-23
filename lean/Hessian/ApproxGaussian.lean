import Hessian.ApproxKernel
import Hessian.Chain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The anisotropic heat equation with scale parameter s = 2√t. -/
open Matrix
noncomputable section
namespace Hessian.Approx
variable {n : ℕ}

private theorem smooth_q (B : Mat n) : ContDiff ℝ 3 (q B) := by
  have hc (i : Fin n) := contDiff_apply (n := 3) ℝ (fun _ : Fin n => ℝ) i
  unfold q mulVec dotProduct
  apply ContDiff.sum
  intro i _
  apply (hc i).mul
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (hc j)

theorem ker_smooth (B : Mat n) (s : ℝ) : ContDiff ℝ 3 (ker B s) :=
  (((smooth_q B).neg.div_const _).exp).div_const _

/-- The spatial derivatives vary continuously with both scale and position. -/
theorem ker_trace_cont (B : Mat n) :
    ContinuousOn (fun p : ℝ × Point n => (B * hessian (ker B p.1) p.2).trace)
      {p | 0 < p.1} := by
  intro p hp
  change 0 < p.1 at hp
  have lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : ℝ → Point n → F} {m : WithTop ℕ∞}
      (h : ContDiffAt ℝ (m + 1) (Function.uncurry f) p) :
      ContDiffAt ℝ m (Function.uncurry fun s => fderiv ℝ (f s)) p := by
    have h' : ContDiffAt ℝ (m + 1)
        (Function.uncurry fun y : ℝ × Point n => f y.1) (p, p.2) :=
      h.comp (f := fun y : (ℝ × Point n) × Point n => (y.1.1, y.2)) (p, p.2)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact h'.fderiv contDiffAt_snd le_rfl
  have h : ContDiffAt ℝ 3 (Function.uncurry (ker B)) p :=
    ((((smooth_q B).contDiffAt.comp p contDiffAt_snd).neg.div
      (contDiffAt_fst.pow 2) (pow_ne_zero _ hp.ne')).exp).div
      (contDiffAt_fst.pow n) (pow_ne_zero _ hp.ne')
  have hd := lift (m := 1) (lift (m := 2) h)
  suffices ht : ContDiffAt ℝ 1
      (fun x : ℝ × Point n => (B * hessian (ker B x.1) x.2).trace) p from
    ht.continuousAt.continuousWithinAt
  simp only [trace, diag_apply, Matrix.mul_apply]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

variable {B : Mat n}

private theorem line_q (hb : B.PosDef) (z : Point n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => q B (z + t • Pi.single i 1)) (2 * (B⁻¹ *ᵥ z) i) 0 := by
  have hs := isHermitian_iff_isSymm.mp hb.inv.isHermitian
  let e : Point n := Pi.single i 1
  have he (v : Point n) : v ⬝ᵥ (B⁻¹ *ᵥ e) = (B⁻¹ *ᵥ v) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_single_one]
  have h : (fun t : ℝ => q B (z + t • e)) =
      fun t : ℝ => q B z + t * (2 * (B⁻¹ *ᵥ z) i) + t^2 * (B⁻¹ *ᵥ e) i := by
    funext t
    simp only [q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, he]
    rw [show e ⬝ᵥ (B⁻¹ *ᵥ z) = _ from single_one_dotProduct i _]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using (((ht.mul_const (2 * (B⁻¹ *ᵥ z) i)).const_add (q B z)).fun_add
    ((ht.fun_pow 2).mul_const ((B⁻¹ *ᵥ e) i)))

private theorem line_ker (hb : B.PosDef) (s : ℝ) (z : Point n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => ker B s (z + t • Pi.single i 1))
      (ker B s z * (-2 / s^2) * (B⁻¹ *ᵥ z) i) 0 := by
  convert (((line_q hb z i).neg.div_const (s^2)).exp).div_const (s^n) using 1
  · rfl
  simp only [ker, Pi.neg_apply, zero_smul, add_zero]
  ring

private theorem first_ker (hb : B.PosDef) (s : ℝ) (z : Point n) (i : Fin n) :
    fderiv ℝ (ker B s) z (Pi.single i 1) = ker B s z * (-2 / s^2) * (B⁻¹ *ᵥ z) i :=
  (Chain.along ((ker_smooth B s).differentiable (by norm_num) z) _).unique (line_ker hb s z i)

theorem ker_hessian (hb : B.PosDef) (s : ℝ) (z : Point n) :
    hessian (ker B s) z =
      ker B s z • ((4 / s^4) • vecMulVec (B⁻¹ *ᵥ z) (B⁻¹ *ᵥ z) -
        (2 / s^2) • B⁻¹) := by
  ext i j
  have h := Chain.along_differential
    (((ker_smooth B s).of_le (show 2 ≤ (3 : WithTop ℕ∞) by norm_num)).contDiffAt (x := z))
    (Pi.single i 1) (Pi.single j 1)
  simp_rw [first_ker hb] at h
  have ht : HasDerivAt (fun t : ℝ => (B⁻¹ *ᵥ (z + t • Pi.single i 1)) j) (B⁻¹ j i) 0 := by
    simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, col_apply]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (B⁻¹ j i)).const_add ((B⁻¹ *ᵥ z) j)
  have hd := h.unique (((line_ker hb s z i).mul_const (-2 / s^2)).mul ht)
  simp only [hessian, Matrix.of_apply, hd, zero_smul, add_zero, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, vecMulVec_apply, (isHermitian_iff_isSymm.mp hb.inv.isHermitian).apply i j]
  ring

theorem ker_trace (hb : B.PosDef) (s : ℝ) (z : Point n) :
    (B * hessian (ker B s) z).trace = ker B s z * (4 / s^4 * q B z - 2 / s^2 * n) := by
  have hB := B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb.det_pos.ne')
  rw [ker_hessian hb, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    mul_vecMulVec, mulVec_mulVec, hB, one_mulVec, trace_smul, trace_sub, trace_smul,
    trace_smul, trace_vecMulVec, trace_one, Fintype.card_fin]
  rfl

theorem ker_pde (hb : B.PosDef) {s : ℝ} (hs : 0 < s) (z : Point n) :
    HasDerivAt (fun t => ker B t z) (s / 2 * (B * hessian (ker B s) z).trace) s := by
  have ht := hasDerivAt_id' s
  have hn : HasDerivAt (fun t : ℝ => t^n) ((n : ℝ) * s^n / s) s := by
    convert ht.fun_pow n using 1
    cases n with
    | zero => simp
    | succ m => rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hs.ne', Nat.succ_sub_one, mul_one]
  rw [ker_trace hb]
  convert (((hasDerivAt_const s (-q B z)).fun_div (ht.fun_pow 2)
    (pow_ne_zero _ hs.ne')).exp).fun_div hn (pow_ne_zero _ hs.ne') using 1
  · rfl
  simp only [ker, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  ring

end Hessian.Approx
