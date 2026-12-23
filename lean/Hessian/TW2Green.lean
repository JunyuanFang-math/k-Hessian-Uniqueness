import Hessian.TW2Energy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Integration by parts on an open set and the full linear case of Theorem 3.1 -/
noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff
namespace TW2
variable {n : ℕ} {U K : Set (Space n)} {u φ : FieldFn n}

def dir (v : Space n) (f : FieldFn n) (x : Space n) := fderiv ℝ f x v

lemma dir_support (v : Space n) (f : FieldFn n) : tsupport (dir v f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hx (by simp [dir,h])

lemma dir_cd (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (v : Space n) :
    ContDiffOn ℝ 1 (dir v u) U :=
  (hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

lemma dir_dir (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x} (hx : x ∈ U) (i j : Fin n) :
    dir (basisVec i) (dir (basisVec j) u) x = hess u x i j := by
  have hd := hu.fderiv_of_isOpen (m := 1) hU le_rfl
  have h := ((hd.differentiableOn one_ne_zero x hx).differentiableAt
    (hU.mem_nhds hx)).hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec j) x)
  unfold dir
  rw [h.fderiv]
  simp [hess]

lemma int_supported (hk : IsCompact K) (hs : K ⊆ U) (hc : ContinuousOn φ U)
    (hp : tsupport φ ⊆ K) (hu : ContinuousOn u U) :
    Integrable (fun x => φ x * u x) volume := by
  have h : Function.support (fun x => φ x * u x) ⊆ K := by
    intro x hx
    apply hp
    apply subset_tsupport
    intro he
    exact hx (by simp [he])
  exact (integrableOn_iff_integrable_of_support_subset h).mp
    (((hc.mul hu).mono hs).integrableOn_compact hk)

lemma ibp (hU : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hc : ContDiff ℝ 1 φ)
    (hp : tsupport φ ⊆ K) (hu : ContDiffOn ℝ 1 u U) (v : Space n) :
    (∫ x, φ x * dir v u x) = - ∫ x, dir v φ x * u x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
  · exact int_supported hk hs
      ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      ((dir_support _ _).trans hp) hu.continuousOn
  · exact int_supported hk hs hc.continuous.continuousOn hp
      ((hu.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn.clm_apply continuousOn_const)
  · exact int_supported hk hs hc.continuous.continuousOn hp hu.continuousOn
  · exact fun x _ => hc.differentiable one_ne_zero x
  · exact fun x hx => (hu.differentiableOn one_ne_zero x (hs (hp hx))).differentiableAt
      (hU.mem_nhds (hs (hp hx)))

lemma green_entry (hU : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hc : ContDiff ℝ 2 φ)
    (hp : tsupport φ ⊆ K) (hu : ContDiffOn ℝ 2 u U) (i j : Fin n) :
    (∫ x, φ x * hess u x i j) = ∫ x, hess φ x j i * u x := by
  have hd : ContDiff ℝ 1 (dir (basisVec i) φ) :=
    (hc.fderiv_right le_rfl).clm_apply contDiff_const
  have h1 := ibp hU hk hs (hc.of_le (by exact one_le_two)) hp (dir_cd hU hu (basisVec j)) (basisVec i)
  have h2 := ibp hU hk hs hd ((dir_support _ _).trans hp)
    (hu.of_le (by exact one_le_two)) (basisVec j)
  rw [h2, neg_neg] at h1
  have hh (x) := dir_dir isOpen_univ hc.contDiffOn (mem_univ x) j i
  simp only [hh] at h1
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h1
  dsimp only
  by_cases hx : x ∈ U
  · rw [dir_dir hU hu hx]
  · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hp h)))
    rw [hz,zero_mul,zero_mul]

lemma hess_entry_cont (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (i j : Fin n) :
    ContinuousOn (fun x => hess u x i j) U := by
  have h := (hu.fderiv_of_isOpen (m := 1) hU le_rfl).fderiv_of_isOpen (m := 0) hU (by simp)
  exact (h.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const

lemma hess_entry_support (φ : FieldFn n) (i j : Fin n) :
    tsupport (fun x => hess φ x i j) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hx (by simp [hess,h])

lemma green (hU : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) (hc : ContDiff ℝ 2 φ)
    (hp : tsupport φ ⊆ K) (hu : ContDiffOn ℝ 2 u U) :
    (∫ x, φ x * F 1 u x) = ∫ x, F 1 φ x * u x := by
  have hleft (i : Fin n) (_ : i ∈ Finset.univ) :=
    int_supported hk hs hc.continuous.continuousOn hp (hess_entry_cont hU hu i i)
  have hright (i : Fin n) (_ : i ∈ Finset.univ) :=
    int_supported hk hs (hess_entry_cont hU hc.contDiffOn i i)
      ((hess_entry_support φ i i).trans hp) hu.continuousOn
  simp only [F, minors, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ hleft,integral_finsetSum _ hright]
  exact Finset.sum_congr rfl fun i _ => green_entry hU hk hs hc hp hu i i

lemma laplace_support (φ : FieldFn n) : tsupport (F 1 φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hh
  have h (i : Fin n) : hess φ x i i = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => hess φ y i i)
      (fun ht => hh (hess_entry_support φ i i ht))
  exact hx (by simp [F, minors, Matrix.trace, h])

/-- Direct proof of (3.1) when k = 1. -/
theorem theorem3_1_linear (n : ℕ) : MassBound n 1 := by
  intro U V hU hV
  obtain ⟨W,hW,hsub⟩ := inside_window hU hV.compact hV.inside
  obtain ⟨φ,hc,hpos,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW.isOpen isClosed_closure hsub
  have hc2 : ContDiff ℝ 2 φ := hc.of_le (by simp)
  have ht : tsupport φ ⊆ closure W := closure_mono hs.subset
  have hΔ := continuous_F hU hc2.contDiffOn 1
  obtain ⟨B,hB⟩ := hW.compact.exists_bound_of_continuousOn (hΔ.mono hW.inside)
  have hz (x) (hx : x ∉ closure W) : F 1 φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (ht (laplace_support φ h))
  have hb (x) : |F 1 φ x| ≤ |B| := by
    by_cases hx : x ∈ closure W
    · exact (Real.norm_eq_abs _).symm.trans_le ((hB x hx).trans (le_abs_self B))
    · simp [hz x hx]
  refine ⟨|B|,abs_nonneg _,fun u hu => ?_⟩
  have hi := int_supported hW.compact hW.inside hc.continuous.continuousOn ht
    (continuous_F hU hu.smooth.1 1)
  have hi' := int_supported hW.compact hW.inside hΔ ((laplace_support φ).trans ht)
    hu.smooth.1.continuousOn
  have hp : 0 ≤ᵐ[volume] (fun x => φ x * F 1 u x) := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U
    · exact mul_nonneg (hpos (mem_range_self x)).1 ((hu.smooth.2 x hx).2 1 le_rfl le_rfl)
    · have hz' : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hW.inside (ht h))
      simp [hz']
  calc
    mass 1 V u = ∫ x in V, φ x * F 1 u x := by
      exact setIntegral_congr_fun hV.isOpen.measurableSet
        fun x hx => by simp [(he x).mp (subset_closure hx)]
    _ ≤ ∫ x, φ x * F 1 u x := setIntegral_le_integral hi hp
    _ = ∫ x, F 1 φ x * u x := green hU hW.compact hW.inside hc2 ht hu.smooth.1
    _ = ∫ x in U, F 1 φ x * u x := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hz _ (fun h => hx (hW.inside h)), zero_mul]
    _ ≤ ∫ x in U, |B| * |u x| := by
      apply integral_mono hi'.integrableOn (hu.finite.abs.const_mul _)
      intro x
      exact (le_abs_self (F 1 φ x * u x)).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
    _ = |B| * size U u ^ 1 := by rw [pow_one, integral_const_mul]; rfl

end TW2
