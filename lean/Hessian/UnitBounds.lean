import Hessian.UnitBarrierBound
import Hessian.UnitContact
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Two smooth barriers control all competitors in Perron's construction. -/
open Metric Set Filter Topology
open scoped ContDiff NNReal
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- A viscosity subsolution cannot touch a strictly superharmonic function
from below at an interior maximum of their difference. -/
theorem Competitor.le_barrier {f w b : Y → ℝ} (hw : Competitor k f w)
    (hk : 1 ≤ k) (hb : ContDiff ℝ ∞ b) (ht : ∀ y ∈ sphere 0 1, f y ≤ b y)
    (hs : ∀ y ∈ ball 0 1, op 1 b y < 0) (x : Y) (hx : x ∈ closedBall 0 1) :
    w x ≤ b x := by
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    ⟨x,hx⟩ (hw.1.sub hb.continuous.continuousOn)
  rcases (mem_closedBall.mp hy).lt_or_eq with hi|hi
  · have hi' := mem_ball.mpr hi
    have hl : IsLocalMax (w - b) y := by
      filter_upwards [isOpen_ball.mem_nhds hi'] with z hz
      exact hm (ball_subset_closedBall hz)
    have ha := (hw.2.1 y hi' b (hb.contDiffAt.of_le (by simp)) hl).1
    exact ((hs y hi').not_ge (ha.2 1 le_rfl hk)).elim
  · have h := mem_sphere.mpr hi
    have hle : w x - b x ≤ w y - b y := hm hx
    exact sub_nonpos.mp (hle.trans (sub_nonpos.mpr ((hw.2.2 y h).trans (ht y h))))

omit [DecidableEq ι] in
private theorem common_lipschitz {u v : Y → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) : ∃ C : ℝ≥0, LipschitzOnWith C u (closedBall 0 1) ∧
      LipschitzOnWith C v (closedBall 0 1) := by
  obtain ⟨a,ha⟩ := hu.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Y) 1) (isCompact_closedBall 0 1)
  obtain ⟨b,hb⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Y) 1) (isCompact_closedBall 0 1)
  exact ⟨max a b, ha.weaken (le_max_left _ _), hb.weaken (le_max_right _ _)⟩

/-- The trace is realized by a lower competitor. Every competitor lies below
the upper barrier, and the two barriers have a common Lipschitz constant. -/
theorem barriers (hk : 1 ≤ k) (hkn : k ≤ N) {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ l b : Y → ℝ, Competitor k f l ∧
      (∀ x ∈ sphere (0 : Y) 1, l x = f x ∧ b x = f x) ∧
      (∀ w, Competitor k f w → ∀ x ∈ closedBall (0 : Y) 1, w x ≤ b x) ∧
      ∃ C : ℝ≥0, LipschitzOnWith C l (closedBall 0 1) ∧
        LipschitzOnWith C b (closedBall 0 1) := by
  obtain ⟨l,b,hl,hb,ht,hs,hu⟩ := unit_barriers hk hkn hf
  exact ⟨l,b,⟨hl.continuous.continuousOn,classical_sub hk hkn hl hs,
    fun x hx => (ht x hx).1.le⟩,ht,
    fun _ hw => hw.le_barrier hk hb (fun x hx => (ht x hx).2.ge) hu,
    common_lipschitz hl hb⟩

end Hessian.Reg.Perron
