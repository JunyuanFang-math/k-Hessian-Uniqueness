import ExistFreeBall
import ExistOne

/-! The Dirichlet problem on the unit ball from semiconcave solutions.
Only the trace is approximated. The right-hand side stays equal to one. -/
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ}

namespace Barrier

theorem collar {u b : Point n → ℝ} (hu : Continuous u) (hb : Continuous b)
    (ht : ∀ x ∈ K n, x ∉ D n → u x = b x) :
    Tendsto (fun x : D n => u x.val - b x.val) (cocompact (D n)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := {x | x ∈ K n ∧ ε ≤ dist (u x - b x) 0}
  have hc : IsCompact S := (compactK n).of_isClosed_subset
    ((compactK n).isClosed.isClosed_le continuousOn_const
      ((hu.sub hb).dist continuous_const).continuousOn) fun _ hx => hx.1
  have hi : S ⊆ D n := by
    intro x hx
    by_contra hn
    have h : ε ≤ dist (u x - b x) 0 := hx.2
    rw [ht x hx.1 hn,sub_self,dist_self] at h
    exact hε.not_ge h
  apply mem_cocompact.mpr
  refine ⟨(Subtype.val : D n → Point n) ⁻¹' S,?_,?_⟩
  · rwa [IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hi]
  · intro x hx
    exact lt_of_not_ge fun h => hx ⟨inside n x.property,h⟩

/-- It suffices to identify the measure in the semiconcave obstacle problem.
The constants in the second difference estimates need not be uniform. -/
theorem normalized (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : ∀ (u : Point n → ℝ) (C : ℝ), Continuous u →
      (∀ x h, u (x+h) + u (x-h) - 2*u x ≤ C*‖h‖^2) →
      (∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
        Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x) →
      (∀ x ∈ D n, ∀ φ, ContDiffAt ℝ 2 φ x → IsLocalMin (u-φ) x →
        Chain.Admissible k (hessian φ x) → F k φ x ≤ 1) →
      hessianMeasure k (liftField (fun x : D n => u x.val)) = dx (D n)) :
    OneUnit n k := by
  intro g l hg
  have hg' : ContDiff ℝ 2 g := (Poisson.analytic hg).contDiff
  have h := local_of_approx hk hkn (isOpenD n) ((compactK n).isBounded.subset (inside n))
    (fun _ => 1) (fun _ => zero_le_one) (fun x => g x.val)
  simp only [ENNReal.ofReal_one,withDensity_const,one_smul] at h
  apply h
  intro ε hε
  obtain ⟨u,C,hu,hsecond,hsub,hsuper,ht⟩ := approximate hk hkn hg' hε
  let b := fun x => max (g x) (min (u x) (g x + ε))
  have hb : Continuous b := hg'.continuous.max (hu.min (hg'.continuous.add continuous_const))
  have he (x) (hx : x ∈ K n) (hn : x ∉ D n) : u x = b x := by
    obtain ⟨h₁,h₂⟩ := ht x hx hn
    rw [show b x = max (g x) (min (u x) (g x + ε)) from rfl,min_eq_left h₂,max_eq_right h₁]
  refine ⟨fun x => u x.val,fun _ => 1,b,hu.comp continuous_subtype_val,
    obstacle_phi hk hkn hu hsub (isOpenD n),?_,collar hu hb he,
    fun _ => ⟨le_rfl,le_add_of_nonneg_right hε.le⟩,?_⟩
  · simpa only [ENNReal.ofReal_one,withDensity_const,one_smul] using hm u C hu hsecond hsub hsuper
  · intro x
    exact abs_le.mpr ⟨(neg_nonpos.mpr hε.le).trans (sub_nonneg.mpr (le_max_left _ _)),
      sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right hε.le) (min_le_right _ _))⟩

end Barrier
end Hessian.Verified
