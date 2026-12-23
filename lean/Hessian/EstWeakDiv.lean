import Hessian.EstCutoff
import Hessian.NewtonDiv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Weak divergence of Newton tensors for twice continuously differentiable fields. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open Hessian.MatrixPart
open scoped Convolution Matrix.Norms.Elementwise
noncomputable section
namespace TW2

variable {n : ℕ} {U : Set (Space n)} {u f : FieldFn n}

private theorem smooth_div (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (j : ℕ) (l : Fin n) :
    ∑ i, (∫ x, dir (basisVec i) f x * tensor (hess u x) j i l) = 0 := by
  let A := fun (i : Fin n) (x : Space n) => tensor (hess u x) j i l
  have hA (i) : ContDiff ℝ 1 (A i) :=
    ((Hessian.Newton.smooth j i l).of_le (by norm_num)).comp
      (Hessian.Newton.Hess_smooth basisVec hu)
  have hd (i) : Continuous (dir (basisVec i) (A i)) :=
    ((hA i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint (i) : Integrable (fun x => f x * dir (basisVec i) (A i) x) :=
    (hf.continuous.mul (hd i)).integrable_of_hasCompactSupport hfc.mul_right
  have hibp (i) := ibp isOpen_univ hfc.isCompact (subset_univ _) hf
    (Subset.refl _) (hA i).contDiffOn (basisVec i)
  have hz (x : Space n) : ∑ i, dir (basisVec i) (A i) x = 0 :=
    Hessian.Newton.div basisVec x j hu l
  have hzero : ∑ i, (∫ x, f x * dir (basisVec i) (A i) x) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simp only [← Finset.mul_sum, hz, mul_zero, integral_zero]
  simp only [hibp, Finset.sum_neg_distrib, neg_eq_zero] at hzero
  exact hzero

private abbrev Bilin (n : ℕ) := Space n →L[ℝ] Space n →L[ℝ] ℝ

local instance : IsBoundedSMul ℝ (Bilin n) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Bilin n)

private def coeff (j : ℕ) (i l : Fin n) (B : Bilin n) :=
  tensor (Matrix.of fun a b => B (basisVec a) (basisVec b)) j i l

private theorem coeff_cont (j : ℕ) (i l : Fin n) : Continuous (coeff j i l) := by
  let M := fun B : Bilin n => Matrix.of fun a b => B (basisVec a) (basisVec b)
  have hc : Continuous M := continuous_matrix fun _ _ =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (Hessian.Newton.smooth j i l).continuous.comp hc

private def mollifier (n m : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨(1 / ((m : ℝ)+1))/2, 1 / ((m : ℝ)+1), by positivity, half_lt_self (by positivity)⟩

private def regularize (m : ℕ) (u : FieldFn n) : FieldFn n :=
  (mollifier n m).normed volume ⋆[lsmul ℝ ℝ, volume] u

private theorem regularize_smooth (hu : ContDiff ℝ 2 u) (m : ℕ) :
    ContDiff ℝ 3 (regularize m u) :=
  (mollifier n m).hasCompactSupport_normed.contDiff_convolution_left _
    (n := 3) (mollifier n m).contDiff_normed hu.continuous.locallyIntegrable

/-- Both derivatives may be taken on the compactly supported C² factor. -/
private theorem regularize_second (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) (m : ℕ) :
    fderiv ℝ (fderiv ℝ (regularize m u)) =
      (mollifier n m).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (fderiv ℝ u) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let ψ := (mollifier n m).normed volume
  have hi : LocallyIntegrable ψ volume := (mollifier n m).integrable_normed.locallyIntegrable
  have h₁ : fderiv ℝ (regularize m u) = ψ ⋆[L.precompR (Space n), volume] fderiv ℝ u :=
    funext fun x => (hc.hasFDerivAt_convolution_right L hi (hu.of_le (by norm_num)) x).fderiv
  rw [h₁]
  funext x
  exact ((hc.fderiv ℝ).hasFDerivAt_convolution_right (L.precompR (Space n)) hi
    (hu.fderiv_right (m := 1) le_rfl) x).fderiv

private theorem regularize_tendsto (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (x : Space n) :
    Tendsto (fun m => fderiv ℝ (fderiv ℝ (regularize m u)) x)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ u) x)) := by
  simp only [regularize_second hu hc]
  have hd := (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hs : Tendsto (fun m => (mollifier n m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right_of_continuous hs hd x

private theorem coeff_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {H : Space n → Y} (hd : Continuous H) (hc : HasCompactSupport H)
    {a : Y → ℝ} (ha : Continuous a) :
    ∃ B : ℝ, ∀ m x, ‖a (((mollifier n m).normed volume ⋆[lsmul ℝ ℝ, volume] H) x)‖ ≤ B := by
  let _ : ProperSpace Y := FiniteDimensional.proper ℝ Y
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuous hd
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Y) (D+(D+D))).exists_bound_of_continuousOn
    ha.continuousOn
  refine ⟨B, ?_⟩
  intro m x
  apply hB
  rw [mem_closedBall, dist_zero_right]
  refine (norm_le_norm_add_norm_sub' _ (H x)).trans (add_le_add (hD x) ?_)
  rw [← dist_eq_norm]
  exact ContDiffBump.dist_normed_convolution_le (φ := mollifier n m) hd.aestronglyMeasurable
    (fun y _ => (dist_le_norm_add_norm _ _).trans (add_le_add (hD y) (hD x)))

private theorem regularize_bound (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (j : ℕ) (i l : Fin n) :
    ∃ B : ℝ, ∀ m x, ‖tensor (hess (regularize m u) x) j i l‖ ≤ B := by
  have hd := (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨B,hB⟩ := coeff_bound hd ((hc.fderiv ℝ).fderiv ℝ) (coeff_cont j i l)
  refine ⟨B, ?_⟩
  intro m x
  change ‖coeff j i l (fderiv ℝ (fderiv ℝ (regularize m u)) x)‖ ≤ B
  rw [regularize_second hu hc]
  exact hB m x

/-- The classical identity passes to compactly supported C² fields. -/
private theorem compact_div (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (j : ℕ) (l : Fin n) :
    ∑ i, (∫ x, dir (basisVec i) f x * tensor (hess u x) j i l) = 0 := by
  have hlim (i : Fin n) :
      Tendsto (fun m => ∫ x, dir (basisVec i) f x * tensor (hess (regularize m u) x) j i l)
        atTop (𝓝 (∫ x, dir (basisVec i) f x * tensor (hess u x) j i l)) := by
    have hd : Continuous (dir (basisVec i) f) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd' : HasCompactSupport (dir (basisVec i) f) :=
      hfc.isCompact.of_isClosed_subset (isClosed_tsupport _) (dir_support _ _)
    obtain ⟨B, hB⟩ := regularize_bound hu hc j i l
    refine tendsto_integral_of_dominated_convergence (fun x => ‖dir (basisVec i) f x‖ * B) ?_
      ((hd.integrable_of_hasCompactSupport hd').norm.mul_const _) ?_ ?_
    · intro m
      have hA : Continuous (fun x => tensor (hess (regularize m u) x) j i l) :=
        (Hessian.Newton.smooth j i l).continuous.comp
          (Hessian.Newton.Hess_smooth basisVec (regularize_smooth hu m)).continuous
      exact (hd.mul hA).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB m x) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      exact (((coeff_cont j i l).tendsto _).comp (regularize_tendsto hu hc x)).const_mul
        (dir (basisVec i) f x)
  have h := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  simp only [smooth_div (regularize_smooth hu _) hf hfc j l] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem cd_of_tsupport {m : ℕ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ m f U) (hs : tsupport f ⊆ U) : ContDiff ℝ m f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq hz

/-- The Newton tensor is divergence free in the sense of distributions for
any C² function. The test function requires just one continuous derivative. -/
theorem weak_newton_div (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hf : ContDiffOn ℝ 1 f U) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U)
    (j : ℕ) (l : Fin n) :
    ∑ i, (∫ x, dir (basisVec i) f x * tensor (hess u x) j i l) = 0 := by
  obtain ⟨V,hV,hfV⟩ := inside_window hU hfc.isCompact hfs
  obtain ⟨W,φ,_,hW,hφ,hs,_,hone,_⟩ := cutoff_exists hU hV
  let v := fun x => φ x * u x
  have hvs : tsupport v ⊆ W := tsupport_mul_subset_left.trans hs
  have hvc : HasCompactSupport v := hW.compact.of_isClosed_subset (isClosed_tsupport _)
    (hvs.trans subset_closure)
  have hv : ContDiff ℝ 2 v :=
    cd_of_tsupport (m := 2) hU (hφ.contDiffOn.mul hu) (hvs.trans hW.sub)
  refine Eq.trans ?_ (compact_div hv hvc (cd_of_tsupport (m := 1) hU hf hfs) hfc j l)
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have he : v =ᶠ[𝓝 x] u := by
      filter_upwards [hV.isOpen.mem_nhds (hfV hx)] with y hy
      exact show φ y * u y = u y by rw [hone y hy, one_mul]
    have hess_eq : hess v x = hess u x := by
      unfold hess
      rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp only [hess_eq]
  · have hz := image_eq_zero_of_notMem_tsupport
      (f := dir (basisVec i) f) (fun h => hx (dir_support _ _ h))
    simp only [hz, zero_mul]

theorem tensor_cont (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (j : ℕ) (i l : Fin n) :
    ContinuousOn (fun x => tensor (hess u x) j i l) U := by
  have hh : ContinuousOn (hess u) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun a b => (hess_entry_cont hU hu a b).domRestrict
  exact (Hessian.Newton.smooth j i l).continuous.comp_continuousOn hh

/-- Sum the weak divergence identities against the components of a test vector field. -/
theorem pair_zero {W : Set (Space n)} (hU : IsOpen U) (hW : Interior W U)
    (hu : ContDiffOn ℝ 2 u U) (j : ℕ) (A : Fin n → FieldFn n)
    (ha : ∀ l, ContDiffOn ℝ 1 (A l) U) (hs : ∀ l, tsupport (A l) ⊆ W) :
    (∫ x in W, ∑ i, ∑ l, tensor (hess u x) j i l * dir (basisVec i) (A l) x) = 0 := by
  have hint (i l : Fin n) : IntegrableOn
      (fun x => tensor (hess u x) j i l * dir (basisVec i) (A l) x) W volume :=
    hW.int ((tensor_cont hU hu j i l).mul
      (((ha l).fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn.clm_apply continuousOn_const))
  have ht (i l : Fin n) :
      (∫ x in W, tensor (hess u x) j i l * dir (basisVec i) (A l) x) =
        ∫ x, dir (basisVec i) (A l) x * tensor (hess u x) j i l := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : dir (basisVec i) (A l) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs l (dir_support _ _ h)))
      rw [hz, mul_zero])]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hint i l))]
  simp_rw [integral_finsetSum _ (fun l _ => hint _ l), ht]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hc : HasCompactSupport (A l) := hW.compact.of_isClosed_subset
    (isClosed_tsupport _) ((hs l).trans subset_closure)
  exact weak_newton_div hU hu (ha l) hc ((hs l).trans hW.sub) j l

end TW2
