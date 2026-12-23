import Hessian.Liouville
import Hessian.UnitTest

/-! Passage from a one-sided estimate for two approximating sequences
to constancy of their common sublinear limit. -/
open Metric MeasureTheory Filter Topology Set
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville
variable {ι : Type*} [Fintype ι]
local notation "Y" => Space ι

/-- One subsequence suffices for both terms of the asymmetric inequality.
Interchanging the two points after passing to the limit recovers the full
Lipschitz estimate on a common set of full measure. -/
theorem limit_on_ball {R D : ℝ} (hR : 0 < R) {u : Y → ℝ} {f w : ℕ → Y → ℝ}
    (hu : IntegrableOn u (ball 0 R) volume)
    (hf : ∀ m, IntegrableOn (f m) (ball 0 R) volume)
    (hw : ∀ m, IntegrableOn (w m) (ball 0 R) volume)
    (ht : Tendsto (fun m => ∫ y in ball 0 R, |f m y - u y|) atTop (𝓝 0))
    (he : Tendsto (fun m => ∫ y in ball 0 R, |w m y - f m y|) atTop (𝓝 0))
    (hbound : ∀ᶠ m in atTop, ∀ x ∈ ball (0 : Y) (R/2), ∀ y ∈ ball (0 : Y) (R/2),
      f m y - w m x ≤ D * ‖y-x‖) :
    ∃ S : Set Y, (∀ᵐ x ∂volume, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S,
      x ∈ ball 0 (R/2) → y ∈ ball 0 (R/2) → ‖u y - u x‖ ≤ D * ‖y-x‖ := by
  let P := volume.restrict (ball (0 : Y) R)
  obtain ⟨φ,hφ,hf'⟩ := subsequence (P := P) hu hf ht
  have hi (i : ℕ) : Integrable (w (φ i) - f (φ i)) P :=
    (show Integrable (w (φ i)) P from hw _).sub (hf _)
  have hh : Tendsto (fun i => ∫ y, |(w (φ i) - f (φ i)) y - (0 : Y → ℝ) y| ∂P)
      atTop (𝓝 0) := by
    simpa only [Pi.sub_apply,Pi.zero_apply,sub_zero,Function.comp_def,P] using
      (he.comp hφ.tendsto_atTop)
  obtain ⟨ψ,hψ,hw'⟩ := subsequence (P := P) (integrable_zero _ _ _) hi hh
  let a := φ ∘ ψ
  have ha : Tendsto a atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let S := {x : Y | x ∈ ball 0 R → Tendsto (fun i => f (a i) x) atTop (𝓝 (u x)) ∧
    Tendsto (fun i => w (a i) x) atTop (𝓝 (u x))}
  have hS : ∀ᵐ x ∂volume, x ∈ S := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    filter_upwards [hf',hw'] with x h₁ h₂
    have h₃ := h₁.comp hψ.tendsto_atTop
    refine ⟨h₃, ?_⟩
    simpa only [Pi.sub_apply,Pi.zero_apply,Function.comp_apply,sub_add_cancel,zero_add,a]
      using h₂.add h₃
  have sub : ball (0 : Y) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have le (x : Y) (hx : x ∈ S) (y : Y) (hy : y ∈ S) (hxr : x ∈ ball 0 (R/2))
      (hyr : y ∈ ball 0 (R/2)) : u y - u x ≤ D * ‖y-x‖ := by
    apply le_of_tendsto ((hy (sub hyr)).1.sub (hx (sub hxr)).2)
    exact (ha.eventually hbound).mono fun i h => h x hxr y hyr
  refine ⟨S,hS,fun x hx y hy hxr hyr => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  have hv := le y hy x hx hyr hxr
  rw [norm_sub_rev x y] at hv
  exact ⟨by linarith, le x hx y hy hxr hyr⟩

/-- Countably many expanding balls yield a common full-measure set for the
estimates. The Lipschitz constants tend to zero there. -/
theorem limit_constant {u : Y → ℝ} {d : ℝ → ℝ} (hg : Tendsto d atTop (𝓝 0))
    (hb : ∀ R ≥ (1:ℝ), ∃ S : Set Y, (∀ᵐ x ∂volume, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S,
      x ∈ ball 0 (R/2) → y ∈ ball 0 (R/2) → ‖u y - u x‖ ≤ d R * ‖y-x‖) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, u x = c := by
  let R := fun n : ℕ => (n:ℝ) + 1
  have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose S hS hs using fun n => hb (R n) (by simp [R])
  have ha : ∀ᵐ x ∂volume, ∀ n, x ∈ S n := ae_all_iff.mpr hS
  obtain ⟨x, hx⟩ := ha.exists
  refine ⟨u x, ha.mono fun y hy => ?_⟩
  have he : Tendsto (fun n => d (R n) * ‖y - x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using (hg.comp hR).mul_const ‖y-x‖
  have hv : ‖u y - u x‖ ≤ 0 := by
    apply ge_of_tendsto he
    filter_upwards [hR.eventually (eventually_gt_atTop (2 * dist x 0)),
      hR.eventually (eventually_gt_atTop (2 * dist y 0))] with n hnx hny
    exact hs n x (hx n) y (hy n) (mem_ball.mpr (by linarith)) (mem_ball.mpr (by linarith))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))

end Hessian.Reg.Perron
