import Hessian.TW2Green
import Hessian.TW2Ellipsoids

/-! # Smooth polar inequalities imply the ellipsoid submean property -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Distributions ContDiff
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {f : FieldFn n}

lemma distribution_entry (hf : ContDiffOn ℝ 2 f Ω) (φ : 𝓓(Ω, ℝ)) (i j : Fin n) :
    distHess (Distribution.ofFun Ω f volume ⊤) φ i j =
    ∫ x, φ x * hess f x i j := by
  have hc : ContDiff ℝ 2 φ := φ.contDiff.of_le (by simp)
  rw [green_entry Ω.isOpen φ.hasCompactSupport φ.tsupport_subset hc Subset.rfl hf i j]
  unfold distHess
  rw [Matrix.of_apply, Distribution.ofFun_apply (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (basisVec i) φ
  have he : ⇑ψ = dir (basisVec i) φ := by
    funext y
    unfold ψ
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
    rfl
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  change lineDeriv ℝ ψ x (basisVec j) * f x = _
  rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, he]
  exact congrArg (fun a => a * f x) (dir_dir isOpen_univ hc.contDiffOn (mem_univ x) j i)

lemma smooth_positive (hf : ContDiffOn ℝ 2 f Ω) {A : Mat n}
    (h : ∀ x ∈ Ω, 0 ≤ (A * hess f x).trace) :
    PositiveFor (Distribution.ofFun Ω f volume ⊤) A := by
  intro φ hp
  have hi (i j : Fin n) : Integrable (fun x => A i j * (φ x * hess f x j i)) volume :=
    (int_supported φ.hasCompactSupport φ.tsupport_subset φ.continuous.continuousOn
      Subset.rfl (hess_entry_cont Ω.isOpen hf j i)).const_mul _
  have hi' (i : Fin n) : Integrable (fun x => ∑ j, A i j * (φ x * hess f x j i)) volume :=
    integrable_finsetSum _ fun j _ => hi i j
  have hh : 0 ≤ ∫ x, ∑ i, ∑ j, A i j * (φ x * hess f x j i) := by
    apply integral_nonneg
    intro x
    by_cases hx : x ∈ Ω
    · have he := mul_nonneg (hp x) (h x hx)
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum] at he
      simp only [mul_left_comm (φ x)] at he
      exact he
    · simp [image_eq_zero_of_notMem_tsupport (f := ⇑φ) (fun ht => hx (φ.tsupport_subset ht))]
  rw [integral_finsetSum _ (fun i _ => hi' i)] at hh
  simp only [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul] at hh
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, distribution_entry hf] using hh

/-- A continuous function is bounded above by an upper-semicontinuous function
that agrees with it almost everywhere on the open domain. -/
lemma continuous_le_usc {v : FieldFn n} (hf : ContinuousOn f Ω)
    (hv : UpperSemicontinuousOn v Ω) (he : ∀ᵐ y ∂volume, y ∈ Ω → f y = v y)
    {x} (hx : x ∈ Ω) : f x ≤ v x := by
  by_contra! hh
  obtain ⟨c,hc,hd⟩ := exists_between hh
  have h₁ := hv x hx c hc
  rw [nhdsWithin_eq_nhds.mpr (Ω.isOpen.mem_nhds hx)] at h₁
  have h₂ := (hf.continuousAt (Ω.isOpen.mem_nhds hx)).eventually (lt_mem_nhds hd)
  have hh' : {y | ¬ (y ∈ Ω → f y = v y)} ∈ 𝓝 x := by
    filter_upwards [Ω.isOpen.mem_nhds hx,h₁,h₂] with y hy hy₁ hy₂
    exact fun h => (hy₁.trans hy₂).ne (h hy).symm
  exact (Measure.measure_pos_of_mem_nhds volume hh').ne' (ae_iff.mp he)

theorem smooth_dual (hk : 1 ≤ k) (linear : LinearRepresentation Ω)
    (hf : ContDiffOn ℝ 2 f Ω)
    (h : ∀ x ∈ Ω, ∀ A : Mat n, Dual k A → 0 ≤ (A * hess f x).trace) :
    KConvex k Ω (fun x => ↑(f x)) := by
  have hp : ∀ A : Mat n, Dual k A → PositiveFor (Distribution.ofFun Ω f volume ⊤) A :=
    fun A ha => smooth_positive hf fun x hx => h x hx A ha
  obtain ⟨v,hv,ha⟩ := (distribution_criterion hk linear _).mpr hp
  have he := Distribution.ofFun_injective (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) hv.2.1 hv.2.2.symm
  have he' : ∀ᵐ y ∂volume, y ∈ Ω → (f y : EReal) = v y := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp he, hv.1] with y hy hy' hΩ
    rw [hy hΩ,EReal.coe_toReal (ha.finiteAbove y hΩ) (hy' hΩ)]
  refine ⟨fun _ _ => EReal.coe_ne_top _, fun a => ?_⟩
  have hcut : cut a (fun x => (f x : EReal)) = (fun x => max a (f x)) := by
    funext x
    rcases le_total a (f x) with hh | hh
    · simp [cut, max_eq_right hh, max_eq_right (EReal.coe_le_coe_iff.mpr hh)]
    · simp [cut, max_eq_left hh, max_eq_left (EReal.coe_le_coe_iff.mpr hh)]
  have hc : ContinuousOn (cut a (fun x => (f x : EReal))) Ω :=
    by rw [hcut]; exact continuousOn_const.sup hf.continuousOn
  have he'' : ∀ᵐ y ∂volume, y ∈ Ω → cut a (fun x => (f x : EReal)) y = cut a v y :=
    he'.mono fun y hy hy' => by simp only [cut,hy hy']
  refine ⟨hc.upperSemicontinuousOn,fun t ht hs => ?_⟩
  obtain ⟨hi,hl⟩ := (ha.trunc a).avg t ht hs
  obtain ⟨A,_,_,hA⟩ := ht
  have hμ : cut a (fun x => (f x : EReal)) =ᵐ[t.μ] cut a v := by
    filter_upwards [t.carried, he''.filter_mono hA.1.ae_le] with y hy heq using heq (hs hy)
  refine ⟨hi.congr hμ.symm, ?_⟩
  rw [integral_congr_ae hμ]
  exact (continuous_le_usc hc (ha.trunc a).usc he'' (hs t.xmem)).trans hl

end TW2
