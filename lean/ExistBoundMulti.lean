import Stability

/-! The quantitative L¹ estimate for k ≥ 2. The Euclidean radius d is
measured from a fixed point a, which can be any point of the domain. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {a : Point n} {d : ℝ}

namespace MultiEstimate

theorem volume_bound (ho : IsOpen Ω) (hd : 0 < d)
    (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2) :
    (dx Ω).real univ ≤ (2*d)^n := by
  let L (i : Fin n) := a i - d
  let U (i : Fin n) := a i + d
  have hsub : Ω ⊆ Icc L U := by
    intro x hx
    have hb (i : Fin n) : L i ≤ x i ∧ x i ≤ U i := by
      have h₁ : (x i - a i) * (x i - a i) ≤ Quadratic.normSq (x-a) :=
        Finset.single_le_sum (f := fun j => (x-a) j * (x-a) j)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h₂ := h₁.trans (ha ⟨x,hx⟩)
      unfold L U
      constructor <;> nlinarith
    exact ⟨fun i => (hb i).1,fun i => (hb i).2⟩
  have hLU : L ≤ U := by intro i; unfold L U; linarith
  have hdiff (i : Fin n) : U i - L i = 2*d := by unfold U L; ring
  rw [measureReal_def, dx, ho.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply,
    image_univ,Subtype.range_val]
  refine (ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne
    (measure_mono (μ := volume) hsub)).trans_eq ?_
  rw [Real.volume_Icc_pi_toReal hLU]
  simp [hdiff]

theorem translated_test (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hd : 0 < d) (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2) :
    ∃ z ∈ admissibleTests k Ω, hessianMeasure k (liftField z) =
      ENNReal.ofReal ((2*(d^2)⁻¹)^k * (n.choose k : ℝ)) • dx Ω := by
  let b := (d^2)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let q := fun x : Point n => Quadratic.q b (-1) (x - a)
  have hs : ContDiff ℝ 2 q := (Quadratic.smooth _ _).comp (contDiff_id.sub contDiff_const)
  have he (x : Point n) : hessian q x = hessian (Quadratic.q b (-1)) (x-a) := by
    have hfirst : fderiv ℝ q = fun y => fderiv ℝ (Quadratic.q b (-1)) (y + (-a)) := by
      funext y
      unfold q
      simp only [sub_eq_add_neg]
      exact fderiv_comp_add_right (-a)
    unfold hessian
    rw [hfirst,fderiv_comp_add_right (-a),sub_eq_add_neg]
  have hc (x : Point n) : closedCone k (hessian q x) := by
    rw [he]
    exact Quadratic.cone hb.le _ _
  have hF (x : Point n) : F k q x = (2*b)^k * (n.choose k : ℝ) := by
    unfold F
    rw [he]
    exact Quadratic.density _ _ _
  have hz : Phi k (liftField (fun x : Ω => q x.val)) :=
    Approx.smooth_phi_on hk hkn ho (fun _ _ => hs.contDiffAt) (fun x _ => hc x)
  refine ⟨_,⟨hz,?_⟩,?_⟩
  · intro x
    have hlow : 0 ≤ b * Quadratic.normSq (x.val-a) :=
      mul_nonneg hb.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hhigh : b * Quadratic.normSq (x.val-a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (ha x) hb.le).trans_eq (inv_mul_cancel₀ (by positivity))
    change b * Quadratic.normSq (x.val-a) + (-1) ∈ Icc (-1 : ℝ) 0
    exact ⟨by linarith,by linarith⟩
  let _ := ho.locallyCompactSpace
  let _ := Locality.finite_dx ho
  let _ := IsFiniteMeasureOnCompacts.smul (dx Ω)
    (ENNReal.ofReal_ne_top (r := (2*b)^k * (n.choose k : ℝ)))
  have hg := hessian_graph hk hkn ho hz
  have h := hg.weak (fun _ => q) (by
    constructor
    · intro K _
      simp [liftField]
    · intro K _
      exact Eventually.of_forall fun _ x _ => ⟨hs.contDiffAt,hc _⟩)
  simp only [smoothMeasure,hF,withDensity_const] at h
  refine h.unique ?_ hg.radon (Locality.radon_of_compact _)
  exact ⟨fun _ _ => (limsup_const _).le, fun _ _ => (liminf_const _).ge⟩

/-- The volume estimate from comparison with the translated quadratic. -/
theorem distribution (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    {v : FieldOn Ω} (hv : BoundaryClass k (hessianMeasure k) v)
    (hd : 0 < d) (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2)
    (t : ℝ) (ht : 0 < t) :
    t^k * (dx Ω).real {x | t < |(v x).toReal|} ≤
      (d^2)^k * (hessianMeasure k v).real univ := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  let _ := boundary_finite C hv
  obtain ⟨z,hz,he⟩ := translated_test hk hkn ho.1 hd ha
  let c := (2*(d^2)⁻¹)^k * (n.choose k : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : ((d^2)^k)⁻¹ ≤ c := by
    rw [← inv_pow]
    have hchoose : (1:ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos hkn
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hchoose)
    exact pow_le_pow_left₀ (by positivity) (by linarith [show 0 < (d^2)⁻¹ by positivity]) _
  let S := {x | t < |(v x).toReal|}
  have hsub : S ⊆ gapSet 0 v t := by
    intro x hx
    change t < |(v x).toReal| at hx
    rw [abs_of_nonpos (EReal.toReal_nonpos (boundary_nonpositive hk hkn ho hv x))] at hx
    have hx' : v x ≠ ⊥ := by
      intro eq
      rw [eq,EReal.toReal_bot,neg_zero] at hx
      exact lt_asymm ht hx
    change v x < (0:EReal) + ↑(-t)
    rw [zero_add, ← EReal.coe_toReal (hv.1.noTop x) hx', EReal.coe_lt_coe_iff]
    linarith
  have hz0 : PaperPhi k (0 : FieldOn Ω) :=
    (paperPhi_iff hk hkn ho.1).mpr (Locality.zero_admissible ho.1)
  have hcap := (proposition_5_2 hk hkn ho hz0 le_rfl hv ht).trans
    (Measure.le_iff'.mp Measure.sub_le univ)
  have hlow : ENNReal.ofReal c * dx Ω S ≤ cap k (hessianMeasure k) (gapSet 0 v t) := by
    have h := (measure_mono (μ := hessianMeasure k (liftField z)) hsub).trans
      (le_iSup (fun w : admissibleTests k Ω =>
        hessianMeasure k (liftField w.val) (gapSet 0 v t)) ⟨z,hz⟩)
    rw [he] at h
    exact h
  have h := ENNReal.toReal_mono (measure_ne_top _ _) ((mul_le_mul_right hlow _).trans hcap)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal hc] at h
  rw [← inv_mul_le_iff₀ (by positivity : 0 < (d^2)^k)]
  change ((d^2)^k)⁻¹ * (t^k * (dx Ω S).toReal) ≤ _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' ENNReal.toReal_nonneg)
    (pow_pos ht k).le).trans h

/-- Substitute the optimal scale in the dyadic estimate. The zero-mass
case follows by taking the cutoff to zero. -/
theorem optimize {I : ℝ≥0∞} {M V : ℝ} (hk : 2 ≤ k) (hd : 0 < d) (hM : 0 ≤ M)
    (hV : V ≤ (2*d)^n)
    (h : ∀ A : ℝ, 0 < A → I ≤ ENNReal.ofReal (A*V + 4*((d^2)^k*M) / A^(k-1))) :
    I ≤ ENNReal.ofReal ((2^n+4) * d^((n:ℝ)+2-(n:ℝ)/k) * M ^ (1/(k:ℝ))) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hM.eq_or_lt with hm|hm
  · subst M
    rw [Real.zero_rpow (one_div_ne_zero hk'),mul_zero]
    have ht : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hl := ENNReal.tendsto_ofReal (ht.mul_const V)
    rw [zero_mul] at hl
    refine ge_of_tendsto hl (Eventually.of_forall fun i => ?_)
    simpa only [mul_zero,zero_div,add_zero] using h _ (stepSize_pos i)
  let A := d^(2-(n:ℝ)/k) * M ^ (1/(k:ℝ))
  have hA : 0 < A := by unfold A; positivity
  have hid : A^k * d^n = (d^2)^k*M := by
    have he : (2-(n:ℝ)/k)*(k:ℝ) + (n:ℝ) = 2*(k:ℝ) := by field_simp; ring
    unfold A
    rw [mul_pow,one_div,Real.rpow_inv_natCast_pow hm.le (by omega),
      ← Real.rpow_mul_natCast hd.le,mul_right_comm,← Real.rpow_natCast d n,
      ← Real.rpow_add hd,he,Real.rpow_mul_natCast hd.le,Real.rpow_two]
  have htail : 4*((d^2)^k*M) / A^(k-1) = 4*A*d^n := by
    apply (div_eq_iff (pow_ne_zero _ hA.ne')).mpr
    rw [← hid, mul_right_comm (4*A), mul_assoc 4 A, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    ring
  have hscale : A*d^n = d^((n:ℝ)+2-(n:ℝ)/k) * M^(1/(k:ℝ)) := by
    unfold A
    rw [mul_right_comm,← Real.rpow_natCast d n,← Real.rpow_add hd]
    congr 2
    ring
  refine (h A hA).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [htail]
  calc
    _ ≤ A*(2*d)^n + 4*A*d^n := add_le_add (mul_le_mul_of_nonneg_left hV hA.le) le_rfl
    _ = (2^n+4) * (A*d^n) := by rw [mul_pow]; ring
    _ = _ := by rw [hscale,mul_assoc]

end MultiEstimate

/-- The estimate (5.7) with an explicit dimensional constant for k ≥ 2. -/
theorem bound_multi (hk : 2 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (v : FieldOn Ω) (hv : BoundaryClass k (hessianMeasure k) v)
    (a : Point n) (d : ℝ) (hd : 0 < d) (ha : ∀ x : Ω, Quadratic.normSq (x.val - a) ≤ d^2) :
    (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
      ENNReal.ofReal ((2^n+4) * d^((n:ℝ)+2-(n:ℝ)/k) *
        (hessianMeasure k v).real univ ^ (1/(k:ℝ))) := by
  let _ := stability_volume_finite ho
  apply MultiEstimate.optimize hk hd measureReal_nonneg (MultiEstimate.volume_bound ho.1 hd ha)
  intro A hA
  exact dyadic_tail_integral hk hv.1.upper.measurable.ereal_toReal.norm
    (mul_nonneg (by positivity) measureReal_nonneg)
    (MultiEstimate.distribution (by omega) hkn ho hv hd ha) hA

end Hessian.Verified
