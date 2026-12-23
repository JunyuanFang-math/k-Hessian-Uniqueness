import ExistBoundOne
import ExistBoundMulti

/-! The two estimates (5.6) use Euclidean diameter, also when the
coordinate space carrying the Hessian measure has the product norm. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n k : ℕ} {Ω : Set (Point n)}

def euclideanDiameter (Ω : Set (Point n)) := diam ((coord n).symm '' Ω)

theorem estimate_5_4 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (v : FieldOn Ω) (hv : BoundaryClass k (hessianMeasure k) v) :
    (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
      ENNReal.ofReal ((2^n+4) * (euclideanDiameter Ω)^((n:ℝ)+2-(n:ℝ)/k) *
        (hessianMeasure k v).real univ ^ (1/(k:ℝ))) := by
  let _ : NeZero n := ⟨by omega⟩
  let e := (coord n).symm
  obtain ⟨a,ha⟩ := ho.2.2.1
  have hb : Bornology.IsBounded (e '' Ω) :=
    (ho.2.2.2.1.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure)
  have hn : Ω.Nontrivial := by
    obtain ⟨y,hy,hne⟩ := (show ∀ᶠ y in 𝓝[≠] a, y ∈ Ω ∧ y ≠ a from
      (Eventually.filter_mono nhdsWithin_le_nhds (ho.1.mem_nhds ha)).and
        self_mem_nhdsWithin).exists
    exact ⟨y,hy,a,ha,hne⟩
  have hd : 0 < euclideanDiameter Ω := diam_pos (hn.image e.injective) hb
  have hA (x : Ω) : Quadratic.normSq (x.val - a) ≤ euclideanDiameter Ω ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hb
      (mem_image_of_mem e x.property) (mem_image_of_mem e ha)) 2
    rw [EuclideanSpace.dist_sq_eq] at h
    simp only [Real.dist_eq,sq_abs] at h
    simp only [pow_two] at h ⊢
    exact h
  rcases hk.eq_or_lt with h | h
  · subst k
    apply (bound_one hkn ho v hv a _ hd hA).trans
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_one,div_one,show (n:ℝ)+2-n = 2 by ring,
      Real.rpow_two,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _)
      (by have : 0 ≤ (2:ℝ)^n := by positivity
          linarith)) measureReal_nonneg
  exact bound_multi h hkn ho v hv a _ hd hA

end Hessian.Verified
