import ExistPolyUnit

/-! A unit right-hand side and polynomial boundary values suffice for
continuous traces and any positive constant density on an interior patch.
We first approximate the rescaled trace, then use homogeneity. -/
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω : Set (Point n)}

theorem constant_trace (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (R : Set Ω) (hr : IsOpen R) (hc : IsCompact (closure R))
    (h : ∀ g : Point n → ℝ, ∀ l : ℕ, g ∈ Poisson.P n l →
      ∃ p : patch R → ℝ, Continuous p ∧ Phi k (liftField p) ∧
        hessianMeasure k (liftField p) = dx (patch R) ∧
        Tendsto (fun y => p y - g y.val) (cocompact (patch R)) (𝓝 0))
    (c : ℝ) (hpos : 0 < c) (w : Ω → ℝ) (hw : Continuous w) :
    ∃ p : patch R → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = ENNReal.ofReal c • dx (patch R) ∧
      Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0) := by
  have hopen := Restriction.isOpen ho.1 R
  have hb := ho.2.2.2.1.subset (patch_subset R)
  let t := c ^ (k : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hpos _
  have he : t ^ k = c := Real.rpow_inv_natCast_pow hpos.le (by omega)
  let v := fun x => w x / t
  have hv : Continuous v := hw.div_const t
  have hone : ∃ u : patch R → ℝ, Continuous u ∧ Phi k (liftField u) ∧
      hessianMeasure k (liftField u) = dx (patch R) ∧
      Tendsto (fun y => u y - v (inc R y)) (cocompact (patch R)) (𝓝 0) := by
    have hu := local_of_approx hk hkn hopen hb (fun _ => 1) (fun _ => zero_le_one)
      (v ∘ inc R)
    simp only [ENNReal.ofReal_one,withDensity_const,one_smul,Function.comp_apply] at hu
    apply hu
    intro ε hε
    obtain ⟨i,hi⟩ := (LocalDirichlet.step_limit.eventually_lt_const (half_pos hε)).exists
    obtain ⟨g,hg,herr⟩ := LocalDirichlet.approximate_trace ho.1 R hr hc v hv i
    obtain ⟨l,b,hb',hbg⟩ := Poisson.approx hb.isCompact_closure hg.continuous (half_pos hε)
    obtain ⟨u,hu',hku,hmu,htu⟩ := h b l hb'
    refine ⟨u,fun _ => 1,b,hu',hku,by simpa only [ENNReal.ofReal_one,withDensity_const,
      one_smul] using hmu,htu,fun _ => ⟨le_rfl,le_add_of_nonneg_right hε.le⟩,?_⟩
    intro y
    exact (abs_sub_le _ (g y.val) _).trans ((add_le_add
      (hbg _ (subset_closure y.property)).le ((herr y).trans hi.le)).trans_eq (add_halves ε))
  obtain ⟨u,hu,hku,hmu,htu⟩ := hone
  have lift : liftField (fun y => t * u y) = fun y => (t : EReal) * liftField u y :=
    funext fun _ => EReal.coe_mul _ _
  refine ⟨fun y => t * u y, continuous_const.mul hu, ?_, ?_, ?_⟩
  · rw [lift]
    exact hku.positive_multiple ht
  · have hm := Homogeneity.scale hopen ((local_laws hk hkn hopen).1.calculus hopen) hku ht
    rw [hmu,← ENNReal.ofReal_pow ht.le,he] at hm
    rw [lift]
    exact hm
  · simpa only [v,mul_sub,mul_div_cancel₀ _ ht.ne',mul_zero] using htu.const_mul t

end Hessian.Verified
