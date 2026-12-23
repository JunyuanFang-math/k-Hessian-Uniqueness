import Hessian.UnitTest

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)



def TestAt (k : ℕ) (u : Y → ℝ) (x : Y) : Prop :=
  ∀ φ : Y → ℝ, ContDiffAt ℝ 2 φ x → IsLocalMax (u - φ) x →
    Chain.Admissible k (D2 φ x) ∧ 1 ≤ op k φ x

theorem TestAt.of_touch {u w : Y → ℝ} {x : Y} (h : TestAt k u x) (e : u x = w x)
    (le : ∀ᶠ y in 𝓝 x, u y ≤ w y) : TestAt k w x := by
  intro ψ hp hm
  apply h ψ hp
  change ∀ᶠ y in 𝓝 x, w y - ψ y ≤ w x - ψ x at hm
  change ∀ᶠ y in 𝓝 x, u y - ψ y ≤ u x - ψ x
  filter_upwards [hm,le] with y hy hy'
  rw [e]
  exact (sub_le_sub hy' le_rfl).trans hy

/-- Insert a local subsolution by taking the larger branch inside a ball. -/
theorem paste {u w f : Y → ℝ} {a : Y} {r : ℝ} (hr : 0 < r)
    (hu : Competitor k f u)
    (hw : ContinuousOn w (closedBall 0 1 ∩ closedBall a r))
    (ht : ∀ x ∈ ball (0 : Y) 1, x ∈ ball a r → TestAt k w x)
    (hb : ∀ x ∈ closedBall (0 : Y) 1, x ∈ sphere a r → w x ≤ u x)
    (hd : ∀ x ∈ sphere (0 : Y) 1, x ∈ ball a r → w x ≤ f x) :
    ∃ v, Competitor k f v ∧ ∀ x ∈ ball a r, w x ≤ v x := by
  classical
  let v := (ball a r).piecewise (fun y => max (u y) (w y)) u
  have eq (y : Y) (hy : y ∈ ball a r) : v y = max (u y) (w y) := by simp [v,hy]
  have le (y : Y) : u y ≤ v y := by
    by_cases h : y ∈ ball a r
    · rw [eq y h]
      exact le_max_left _ _
    · simp [v,h]
  have ge (y : Y) (hy : y ∈ ball a r) : w y ≤ v y := (le_max_right _ _).trans_eq (eq y hy).symm
  refine ⟨v,⟨?_,?_,?_⟩,ge⟩
  · apply ContinuousOn.piecewise
    · rw [frontier_ball _ hr.ne']
      exact fun y hy => max_eq_left (hb y hy.1 hy.2)
    · rw [closure_ball _ hr.ne']
      exact (hu.1.mono inter_subset_left).sup hw
    · exact hu.1.mono inter_subset_left
  · intro y hy
    by_cases h : u y = v y
    · exact TestAt.of_touch (hu.2.1 y hy) h (Eventually.of_forall le)
    have hya : y ∈ ball a r := by
      by_contra hn
      exact h (by simp [v,hn])
    have hwv : w y = v y := by
      rw [eq _ hya] at h ⊢
      rcases le_total (u y) (w y) with l|l
      · exact (max_eq_right l).symm
      · exact (h (max_eq_left l).symm).elim
    exact (ht y hy hya).of_touch hwv (eventually_of_mem (isOpen_ball.mem_nhds hya) ge)
  · intro y hy
    by_cases h : y ∈ ball a r
    · rw [eq y h]
      exact max_le (hu.2.2 y hy) (hd y hy h)
    · simpa [v,h] using hu.2.2 y hy

end Hessian.Reg.Perron
