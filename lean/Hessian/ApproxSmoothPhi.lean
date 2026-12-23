import Hessian.ApproxTest
import Hessian.ApproxSeparation

/-! A smooth function with Hessian in the closed cone passes the viscosity tests. -/

open Filter Set Topology
noncomputable section
namespace Hessian.Approx

variable {n : ℕ}

/-- The coordinate quadratic form agrees with the second directional differential. -/
private theorem hessian_form (f : Point n → ℝ) (x b : Point n) :
    fderiv ℝ (fderiv ℝ f) x b b = dotProduct b ((hessian f x).mulVec b) := by
  let A := fderiv ℝ (fderiv ℝ f) x
  let e := fun i : Fin n => (Pi.single i 1 : Point n)
  have he : (∑ i, b i • e i) = b := by
    ext i
    simp [e, Finset.sum_apply, Pi.single_apply]
  calc
    _ = A (∑ i, b i • e i) (∑ i, b i • e i) := by rw [he]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum, hessian, Matrix.of_apply, A, e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

private theorem lower_taylor {f : Point n → ℝ} {x : Point n} (hf : ContDiffAt ℝ 2 f x)
    (b : Point n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, f x + t * fderiv ℝ f x b +
      t^2 * dotProduct b ((hessian f x).mulVec b) / 2 - ε * t^2 * ‖b‖^2 ≤ f (x + t • b) := by
  have ht : Tendsto (fun t : ℝ => x + t • b) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const b).const_add x
  have hd : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  filter_upwards [ht.eventually (taylor_bound (show ContDiffAt ℝ 2 (-f) x from hf.neg) hε)]
    with t h
  simp only [hd, fderiv_neg, neg_apply, Pi.neg_apply, add_sub_cancel_left, map_smul, smul_apply,
    smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hessian_form] at h
  linarith

/-- At an upper contact the test Hessian dominates the ordinary Hessian. -/
private theorem contact_psd {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    {f : Point n → ℝ} {x : Ω} (hf : ContDiffAt ℝ 2 f x.val)
    {c : ℝ} {p : Point n} {A : Mat n} (hA : A.IsSymm)
    (h : touches (fun y : Ω => ↑(f y.val)) x c p A) :
    (A - hessian f x.val).PosSemidef := by
  have hs : (hessian f x.val).IsSymm := by
    ext i j
    exact hf.isSymmSndFDerivAt (by simp) _ _
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hA.sub hs))
  intro b
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  obtain ⟨hc,hh⟩ := h
  have hc' : f x.val = c := EReal.coe_eq_coe_iff.mp hc
  subst c
  have hl : ∀ᶠ y in 𝓝 x.val, f y ≤ f x.val + (∑ i, p i * (y i - x.val i)) +
      (∑ i, ∑ j, A i j * (y i - x.val i) * (y j - x.val j)) / 2 := by
    rw [← hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    exact hh.mono fun _ hy => EReal.coe_le_coe_iff.mp hy
  have hd : ∀ᶠ t : ℝ in 𝓝 0, f (x.val + t • b) ≤ f x.val + t * dotProduct p b +
      t^2 * dotProduct b (A.mulVec b) / 2 := by
    have ht : Tendsto (fun t : ℝ => x.val + t • b) (𝓝 0) (𝓝 x.val) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const b).const_add x.val
    filter_upwards [ht.eventually hl] with t h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at h
    refine h.trans_eq ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  by_contra! hneg
  obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt (neg_pos.mpr hneg) (2 * ‖b‖^2)
  have hlower := lower_taylor hf b hε
  have hpair := hd.and hlower
  have hboth := (hpair.and (hn.eventually hpair)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t,ht,⟨h1,h2⟩,h3,h4⟩ := (eventually_mem_nhdsWithin.and hboth).exists
  change 0 < t at ht
  have hmul := mul_lt_mul_of_pos_left he (sq_pos_of_pos ht)
  linarith

/-- The classical admissibility inequalities imply viscosity k-convexity. -/
theorem smooth_phi_on {k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hΩ : IsOpen Ω) {f : Point n → ℝ} (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x)
    (hc : ∀ x ∈ Ω, closedCone k (hessian f x)) : Phi k (fun x : Ω => ↑(f x.val)) := by
  refine ⟨(continuous_coe_real_ereal.comp (show Continuous (fun x : Ω => f x.val) from
    continuous_iff_continuousAt.mpr fun x => (hf _ x.property).continuousAt.comp
      continuous_subtype_val.continuousAt)).upperSemicontinuous, fun _ => EReal.coe_ne_top _, ?_, ?_⟩
  · rintro _ _ ⟨x,hx⟩
    exact ⟨x,hx,EReal.coe_ne_bot _⟩
  intro x c p A hA ht
  have hs : (hessian f x.val).IsSymm := by
    ext i j
    exact (hf _ x.property).isSymmSndFDerivAt (by simp) _ _
  have hd := contact_psd hΩ (hf _ x.property) hA ht
  have hadd : closedCone k (A - hessian f x.val) := by
    intro j _ _
    exact Finset.sum_nonneg fun S _ => (hd.submatrix (fun i : S => i.val)).det_nonneg
  apply cone_of_elliptic hk hkn hA
  intro B _ hp
  have h := hp _ (hA.sub hs) hadd
  rw [Matrix.mul_sub, Matrix.trace_sub] at h
  exact (hp _ hs (hc _ x.property)).trans (sub_nonneg.mp h)

/-- The classical admissibility inequalities imply viscosity k-convexity. -/
theorem smooth_phi {k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hΩ : IsOpen Ω) {f : Point n → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ Ω, closedCone k (hessian f x)) : Phi k (fun x : Ω => ↑(f x.val)) :=
  smooth_phi_on hk hkn hΩ (fun _ _ => hf.contDiffAt) hc

end Hessian.Approx
