import Hessian.EstTests

/-! The smooth test criterion for the Laplacian by Green's identity. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Hessian

theorem smooth_tests_one {n : ℕ} (_hn : 1 ≤ n) : SmoothTests n 1 := by
  intro U V hU hV w hw _ hd φ hc hs
  have hφ : tsupport φ ⊆ closure V := hs.trans subset_closure
  have hΔ := TW2.continuous_F hU hc.contDiffOn 1
  obtain ⟨B,hB⟩ := hV.compact.exists_bound_of_continuousOn (hΔ.mono hV.inside)
  have hb (x : TW2.Space n) : |TW2.F 1 φ x| ≤ |B| := by
    by_cases hx : x ∈ closure V
    · exact (Real.norm_eq_abs _).symm.trans_le ((hB x hx).trans (le_abs_self B))
    have h : TW2.F 1 φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hφ (TW2.laplace_support φ h)))
    simp [h]
  have hint {f : TW2.FieldFn n} (hf : TW2.SmoothK 1 U f) :
      IntegrableOn (fun x => TW2.F 1 φ x * f x) U volume :=
    (TW2.int_supported hV.compact hV.inside hΔ ((TW2.laplace_support φ).trans hφ)
      hf.1.continuousOn).integrableOn
  have he {f : TW2.FieldFn n} (hf : TW2.SmoothK 1 U f) :
      (∫ x in V, φ x * TW2.F 1 f x) = ∫ x in U, TW2.F 1 φ x * f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hs h)), zero_mul]),
      TW2.green hU hV.compact hV.inside hc hφ hf.1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : TW2.F 1 φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hV.sub (hs (TW2.laplace_support φ h))))
    rw [h,zero_mul]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ht : Tendsto (fun z : ℕ × ℕ => |B| * ∫ x in U, |w z.1 x - w z.2 x|) atTop
      (𝓝 0) := by simpa using hd.const_mul |B|
  obtain ⟨⟨a,b⟩,hab⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm⟩ := eventually_atTop.mp hw
  refine ⟨max m (max a b), fun i hi' j hj' => ?_⟩
  obtain ⟨hi,hii⟩ := hm i ((le_max_left _ _).trans hi')
  obtain ⟨hj,hji⟩ := hm j ((le_max_left _ _).trans hj')
  refine lt_of_le_of_lt ?_ (hab (i,j) ⟨by change a ≤ i; omega,by change b ≤ j; omega⟩)
  dsimp only
  rw [Real.dist_eq, he hi, he hj, ← integral_sub (hint hi) (hint hj), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_on ((hint hi).sub (hint hj)).abs
    ((hii.sub hji).abs.const_mul |B|) hU.measurableSet
  intro x _
  simp only [Pi.sub_apply, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

end Hessian
