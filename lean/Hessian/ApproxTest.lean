import Hessian.Sigma
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! Passing from quadratic upper tests to smooth upper tests. -/

open Filter Set
open scoped Topology
noncomputable section
namespace Hessian.Approx

/-- Estimate the Taylor remainder along the segment from x to y. -/
theorem taylor_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, f y ≤ f x + fderiv ℝ f x (y-x) +
      fderiv ℝ (fderiv ℝ f) x (y-x) (y-x) / 2 + ε * ‖y-x‖ ^ 2 := by
  let D := fderiv ℝ f
  let A := fderiv ℝ D x
  have hd : DifferentiableAt ℝ D x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((hd.hasFDerivAt.isLittleO.def hε).and (hf.eventually (by norm_num)))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,fun y hy => ?_⟩
  let v := y-x
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hnorm t ht).trans_lt (by rwa [dist_eq_norm] at hy)
  let g := fun t : ℝ => f (x + t • v) - t * D x v - t ^ 2 * A v v / 2
  let d := fun t : ℝ => (D (x + t • v) - D x - A (t • v)) v
  have hg (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
    have ht' : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hft : HasDerivAt (fun s : ℝ => f (x + s • v)) (D (x + t • v) v) t :=
      ((h (hseg t ht)).2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht'
    convert (hft.sub ((hasDerivAt_id' t).mul_const (D x v))).sub
        ((((hasDerivAt_id' t).pow 2).mul_const (A v v)).div_const 2) using 1
    simp only [d, sub_apply, map_smul, smul_apply,
      smul_eq_mul]
    ring
  have hbound (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖d t‖ ≤ ε * ‖v‖ ^ 2 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hd' := (h (hseg t ht')).1
    simp only [add_sub_cancel_left] at hd'
    rw [sq, ← mul_assoc]
    exact ((D (x + t • v) - D x - A (t • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd'.trans
        (mul_le_mul_of_nonneg_left (hnorm t ht') hε.le)) (norm_nonneg _))
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hg t ht).hasDerivWithinAt) hbound
  have hub := (le_abs_self _).trans (show |g 1 - g 0| ≤ ε * ‖v‖^2 from hdiff)
  simp only [g, v, one_smul, zero_smul, add_sub_cancel, one_mul, zero_mul,
    one_pow, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, add_zero] at hub
  dsimp only [A, D] at hub
  linarith

variable {n k : ℕ}

private lemma coord (v : Point n) :
    (∑ i, v i • (Pi.single i 1 : Point n)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma norm_sq_le (v : Point n) : ‖v‖^2 ≤ ∑ i, (v i)^2 := by
  have hn : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hn, sq_abs]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma linear (f : Point n → ℝ) (x v : Point n) :
    fderiv ℝ f x v = ∑ i, fderiv ℝ f x (Pi.single i 1) * v i := by
  calc
    _ = fderiv ℝ f x (∑ i, v i • (Pi.single i 1 : Point n)) := by rw [coord]
    _ = _ := by simp [map_sum, mul_comm]

private lemma quad (f : Point n → ℝ) (x v : Point n) :
    fderiv ℝ (fderiv ℝ f) x v v = ∑ i, ∑ j, hessian f x i j * v i * v j := by
  let A := fderiv ℝ (fderiv ℝ f) x
  let w (i : Fin n) := (Pi.single i 1 : Point n)
  calc
    _ = A (∑ i, v i • w i) (∑ i, v i • w i) := by rw [show ∑ i, v i • w i = v from coord v]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, hessian, Matrix.of_apply, A, w]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma shift (A : Mat n) (v : Point n) (ε : ℝ) :
    (∑ i, ∑ j, (A + (2 * ε) • (1 : Mat n)) i j * v i * v j) =
      (∑ i, ∑ j, A i j * v i * v j) + 2 * ε * (∑ i, (v i)^2) := by
  simp [Matrix.one_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    sq, mul_assoc]

/-- Every smooth upper test has its Hessian in the closed cone. -/
theorem test_smooth {Ω : Set (Point n)} {u : FieldOn Ω} (hu : Phi k u)
    {x : Ω} {f : Point n → ℝ} (hf : ContDiffAt ℝ 2 f x.val) (he : u x = ↑(f x.val))
    (hle : ∀ᶠ y in 𝓝 x, u y ≤ ↑(f y.val)) : closedCone k (hessian f x.val) := by
  have hs : (hessian f x.val).IsSymm := by
    ext i j
    exact hf.isSymmSndFDerivAt (by simp) _ _
  have hc (ε : ℝ) (hε : 0 < ε) : closedCone k (hessian f x.val + (2 * ε) • (1 : Mat n)) := by
    apply hu.test x (f x.val) (fun i => fderiv ℝ f x.val (Pi.single i 1))
      _ (hs.add (Matrix.isSymm_one.smul _))
    refine ⟨he, ?_⟩
    filter_upwards [hle, continuous_subtype_val.continuousAt.eventually (taylor_bound hf hε)]
      with y hy h
    refine hy.trans (EReal.coe_le_coe_iff.mpr (h.trans ?_))
    rw [linear, quad, shift]
    simp only [Pi.sub_apply]
    have hh := mul_le_mul_of_nonneg_left (norm_sq_le (y.val-x.val)) hε.le
    simp only [Pi.sub_apply] at hh
    linarith
  intro j hj hjk
  rw [Sigma.sigma_eq]
  have ht : Tendsto (fun ε : ℝ => hessian f x.val + (2*ε) • (1 : Mat n))
      (𝓝[>] 0) (𝓝 (hessian f x.val)) := by
    have hd : Continuous (fun ε : ℝ => hessian f x.val + (2*ε) • (1 : Mat n)) := by fun_prop
    simpa using (hd.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ((MatrixPart.continuous_sigma j).continuousAt.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [Function.comp_apply, Sigma.sigma_eq] using hc ε hε j hj hjk

end Hessian.Approx
