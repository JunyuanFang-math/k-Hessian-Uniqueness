import Hessian.WindowUpper
import Hessian.SpaceLift

/-! The L¹ limit on expanding balls has an entire admissible representative.
The upper relaxed limit is used only for the function. Weak convergence of
the associated Hessian measures is a separate statement. -/
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Hessian.Reg
open Conditional TW2Bridge ClassicalBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- Pull back to the product coordinates in the definition of k-convexity. -/
private theorem window_pull {p : ℕ → Y → ℝ}
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k (0 : Y) R (p i))
    (K : Set (Point N)) (hK : IsCompact K) :
    let e := (coord N).symm.trans (changeBasis ι).toContinuousLinearEquiv
    ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ 2 (p i ∘ e) x ∧ closedCone k (hessian (p i ∘ e) x) := by
  intro e
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : Y)).mp (hK.image e.continuous).isBounded
  filter_upwards [hp (max R 1) (lt_max_of_lt_right zero_lt_one)] with i hi x hx
  have hy : e x ∈ ball 0 (max R 1) :=
    ball_subset_ball (le_max_left _ _) (hR (mem_image_of_mem _ hx))
  obtain ⟨hsm,hcone⟩ := hi _ hy
  refine ⟨hsm.comp x e.contDiff.contDiffAt,?_⟩
  have he : (p i ∘ e) ∘ coord N = p i ∘ changeBasis ι := by
    funext z
    change p i (changeBasis ι ((coord N).symm (coord N z))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have h := hess_comp (p i ∘ e) ((coord N).symm x)
  rw [he, ContinuousLinearEquiv.apply_symm_apply, changeBasis_H] at h
  rw [← h]
  exact hcone.2

/-- Closure of the admissible class in local L¹ for sequences smooth
and admissible eventually on every fixed ball. -/
theorem window_closure (hk : 1 ≤ k) (hkn : k ≤ N) {p : ℕ → Y → ℝ} {f : Y → ℝ}
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k (0 : Y) R (p i))
    (hi : LocallyIntegrable f volume)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ y in ball 0 R, |p i y - f y|) atTop (𝓝 0)) :
    realAdmissible k f := by
  let e := (coord N).symm.trans (changeBasis ι).toContinuousLinearEquiv
  have ep : MeasurePreserving e volume volume :=
    (changeBasis ι).measurePreserving.comp (coord_symm_volume N)
  have he := window_relaxed_ae hk hp hi hl
  have hh := relaxed_homeomorph e.toHomeomorph p
  have ht (x : Point N) : relaxed (fun i => p i ∘ e) x ≠ ⊤ := by
    rw [show relaxed (fun i => p i ∘ e) x = relaxed p (e x) from hh x]
    exact window_relaxed_finite hk hp hi hl _
  have hf : ∀ᵐ x ∂volume, relaxed (fun i => p i ∘ e) x ≠ ⊥ := by
    filter_upwards [ep.quasiMeasurePreserving.ae he] with x hx
    rw [show relaxed (fun i => p i ∘ e) x = relaxed p (e x) from hh x, hx]
    exact EReal.coe_ne_bot _
  have ha := Relaxed.phi hk hkn (a := fun i => p i ∘ e) (window_pull hp) ht hf
  refine ⟨relaxed p,?_,he⟩
  have eq : relaxed p ∘ spaceChart ι =
      fun x : (univ : Set (Point N)) => relaxed (fun i => p i ∘ e) x.val :=
    funext fun x => (hh x.val).symm
  unfold admissible
  rwa [eq]

end Hessian.Reg
