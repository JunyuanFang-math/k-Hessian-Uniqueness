import Hessian.EstForm
import Hessian.ApproxTest

/-! The linearized k-Hessian operator annihilates directional derivatives
of smooth solutions with constant right-hand side. At a local maximum
its value is nonpositive for every admissible coefficient matrix. -/
open TW2 Filter Set Topology Matrix
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace Hessian.Gradient

variable {n : ℕ} {u : TW2.FieldFn n} {x : TW2.Space n}

private theorem dir_twice (hu : ContDiffAt ℝ 2 u x) (a b : TW2.Space n) :
    dir a (dir b u) x = fderiv ℝ (fderiv ℝ u) x a b := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private theorem dir_comm (hu : ContDiffAt ℝ 2 u x) (a b : TW2.Space n) :
    dir a (dir b u) x = dir b (dir a u) x := by
  rw [dir_twice hu,dir_twice hu]
  exact hu.isSymmSndFDerivAt (by simp) a b

private theorem dir_two (hu : ContDiffAt ℝ 3 u x) (e : TW2.Space n) :
    ContDiffAt ℝ 2 (dir e u) x :=
  (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

private theorem along_hess (hu : ContDiffAt ℝ 3 u x) (e : TW2.Space n) :
    HasDerivAt (fun t : ℝ => hess u (x + t • e)) (hess (dir e u) x) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let a := basisVec i
  let b := basisVec j
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const e).const_add x
  have he : dir e (dir b u) =ᶠ[𝓝 x] dir b (dir e u) := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact dir_comm (hy.of_le (by norm_num)) e b
  have h : dir e (dir a (dir b u)) x = hess (dir e u) x i j := by
    rw [dir_comm (dir_two hu b),show dir a (dir e (dir b u)) x = dir a (dir b (dir e u)) x
      from congrArg (fun l : TW2.Space n →L[ℝ] ℝ => l a) (he.fderiv_eq (𝕜 := ℝ)),
      dir_twice (dir_two hu e)]
    rfl
  have hd : ContDiffAt ℝ 1 (dir a (dir b u)) x :=
    ((dir_two hu b).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  rw [← h]
  refine (ClassicalBounds.along (hd.differentiableAt one_ne_zero) e).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (hu.eventually (by norm_num))] with t ht'
  exact (dir_twice (ht'.of_le (by norm_num)) a b).symm

/-- Differentiate the equation once in a fixed direction. -/
theorem differentiate {k : ℕ} (hk : 2 ≤ k) (_hkn : k ≤ n) {U : Set (TW2.Space n)}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) {c : ℝ} (hf : ∀ y ∈ U, TW2.F k u y = c)
    (hx : x ∈ U) (e : TW2.Space n) :
    TW2.tap (k-1) (TW2.hess u x) (TW2.hess (TW2.dir e u) x) = 0 := by
  have hx' : ContDiffAt ℝ 3 u x := (hu.contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  have hs : (hess (dir e u) x)ᵀ = hess (dir e u) x := by
    ext i j
    exact (dir_two hx' e).isSymmSndFDerivAt (by simp) _ _
  have h := (((SmoothIBP.sigma_smooth (n := n) (k-1+1)).differentiable (by norm_num)
    (hess u x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (along_hess hx' e) (by simp))
  refine (SmoothIBP.first_variation (k-1) (hess u x) _ hs).symm.trans ?_
  refine h.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const e).const_add x
  filter_upwards [ht.eventually (ho.mem_nhds hx)] with t ht'
  simp only [Function.comp_apply,show k-1+1 = k by omega,← TW2Bridge.minors_eq_sigma]
  exact hf _ ht'

private theorem form (u : TW2.FieldFn n) (x e : TW2.Space n) :
    e.ofLp ⬝ᵥ ((hess u x) *ᵥ e.ofLp) = fderiv ℝ (fderiv ℝ u) x e e := by
  have he : (∑ i, e.ofLp i • basisVec i) = e := by
    ext j
    have h := map_sum (EuclideanSpace.proj j (𝕜 := ℝ)) (fun i => e.ofLp i • basisVec i)
      Finset.univ
    change (EuclideanSpace.proj j (𝕜 := ℝ)) _ = _
    rw [h]
    simp [basisVec,EuclideanSpace.single,PiLp.single_apply]
  calc
    _ = fderiv ℝ (fderiv ℝ u) x (∑ i, e.ofLp i • basisVec i) (∑ i, e.ofLp i • basisVec i) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
        Matrix.mulVec,dotProduct,Finset.mul_sum,hess,Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [he]

theorem hess_grad (hu : ContDiffAt ℝ 2 u x) (e : TW2.Space n) :
    e.ofLp ⬝ᵥ ((TW2.hess u x) *ᵥ e.ofLp) = TW2.dir e (TW2.dir e u) x :=
  (form u x e).trans (dir_twice hu e e).symm

private theorem nonpos (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) (e : TW2.Space n) :
    fderiv ℝ (fderiv ℝ u) x e e ≤ 0 := by
  by_contra! h
  obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt h (2 * ‖e‖ ^ 2)
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const e).const_add x
  have hl : ∀ᶠ y in 𝓝 x, u y ≤ u x := hm
  have hn := ht.eventually (hl.and (Approx.taylor_bound
    (show ContDiffAt ℝ 2 (-u) x from hu.neg) hε))
  obtain ⟨t,ht',hm',hty⟩ := (eventually_mem_nhdsWithin.and
    (hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have hd : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ => fderiv_neg
  simp only [hd,fderiv_neg,neg_apply,Pi.neg_apply,hm.fderiv_eq_zero,
    zero_apply,add_sub_cancel_left,map_smul,smul_apply,smul_eq_mul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hty
  linarith [mul_lt_mul_of_pos_left he (sq_pos_of_pos (show 0 < t from ht'))]

/-- The linearized maximum principle at a local maximum. -/
theorem tap_max {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {A : Hessian.Mat n}
    (hA : Chain.Admissible k A) {f : TW2.FieldFn n} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) : TW2.tap (k-1) A (TW2.hess f x) ≤ 0 := by
  have hs : (hess f x).IsSymm := by
    ext i j
    exact hf.isSymmSndFDerivAt (by simp) _ _
  have hp : (-hess f x).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hs.neg)
    intro b
    rw [star_trivial,Matrix.neg_mulVec,dotProduct_neg,neg_nonneg]
    exact (form f x (WithLp.toLp 2 b)).trans_le (nonpos hf hm _)
  have hc : Cone k (-hess f x) := by
    apply (TW2Bridge.cone_iff _ _).mpr
    refine ⟨hs.neg,?_⟩
    intro j _ _
    exact Finset.sum_nonneg fun S _ => (hp.submatrix (fun i : S => i.val)).det_nonneg
  have h := tap_pos hkn (show k-1 < k by omega) ((TW2Bridge.cone_iff _ _).mpr hA) hc
  simpa only [tap,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_nonneg] using h

end Hessian.Gradient
