import Hessian.EstIntegrable
import Hessian.EstBalls

/-! One constant for both estimates and all the orders in Theorem 2.3. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

open Metric

private theorem finite_bound {P : ℕ → ℝ → Prop}
    (hm : ∀ j C D, C ≤ D → P j C → P j D)
    (h : ∀ j ≤ k, ∃ C, 0 ≤ C ∧ P j C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, P j C := by
  induction k with
  | zero =>
    obtain ⟨C,hC,hp⟩ := h 0 le_rfl
    exact ⟨C,hC,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hp⟩
  | succ k ih =>
    obtain ⟨C,hC,hp⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨D,_,hd⟩ := h (k+1) le_rfl
    refine ⟨max C D,hC.trans (le_max_left _ _),fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · exact hm _ _ _ (le_max_right _ _) hd
    exact hm _ _ _ (le_max_left _ _) (hp _ (by omega))

theorem uniform_ball_bounds (hkn : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input k (ball x (2*R)) u →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
       mass j (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j) *
         (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j) ∧
      ∀ j : ℕ, j+2 ≤ k →
       gradMass j 2 (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j-2) *
         (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ (j+2) := by
  let P := fun (j : ℕ) (C : ℝ) => ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
    Input k (ball x (2*R)) u →
    (1 ≤ j → mass j (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j) *
      (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j) ∧
    (j+2 ≤ k → gradMass j 2 (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j-2) *
      (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ (j+2))
  have hm (j : ℕ) (C D : ℝ) (h : C ≤ D) (hp : P j C) : P j D := by
    intro x R hR u hu
    have hs : 0 ≤ size (ball x (2*R)) u := integral_nonneg fun _ => abs_nonneg _
    constructor
    · intro hj
      exact ((hp x R hR hu).1 hj).trans (by gcongr)
    · intro hj
      exact ((hp x R hR hu).2 hj).trans (by gcongr)
  have h (j : ℕ) (hj : j ≤ k) : ∃ C, 0 ≤ C ∧ P j C := by
    have h₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x R, 0 < R → ∀ {u : FieldFn n},
        Input k (ball x (2*R)) u → 1 ≤ j → mass j (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j) *
          (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j := by
      by_cases h : 1 ≤ j
      · obtain ⟨C,hC,hh⟩ := local_mass hkn h hj
        exact ⟨C,hC,fun x R hR _ hu _ => hh x R hR hu⟩
      exact ⟨0,le_rfl,fun _ _ _ _ _ h' => (h h').elim⟩
    obtain ⟨C,hC,hc⟩ := h₁
    by_cases h : j+2 ≤ k
    · obtain ⟨D,hD,hd⟩ := local_weighted hkn h
      refine ⟨C+D,by positivity,?_⟩
      intro x R hR u hu
      have hs : 0 ≤ size (ball x (2*R)) u := integral_nonneg fun _ => abs_nonneg _
      constructor
      · intro h'
        exact (hc x R hR hu h').trans (by gcongr; linarith)
      · intro _
        exact (hd x R hR hu).trans (by gcongr; linarith)
    exact ⟨C,hC,fun x R hR _ hu => ⟨hc x R hR hu,fun h' => (h h').elim⟩⟩
  obtain ⟨C,hC,hb⟩ := finite_bound hm h
  exact ⟨C,hC,fun x R hR _ hu =>
    ⟨fun j hj hjk => (hb j hjk x R hR hu).1 hj,fun j hj => (hb j (by omega) x R hR hu).2 hj⟩⟩

theorem local_estimates (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      SmoothK k (ball x (2*R)) u → (∀ y ∈ ball x (2*R), u y ≤ 0) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
       mass j (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j) *
         (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j) ∧
      ∀ j : ℕ, j+2 ≤ k →
       gradMass j 2 (ball x R) u ≤ C * R ^ ((n:ℝ)-2*j-2) *
         (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ (j+2) := by
  obtain ⟨C,hC,h⟩ := uniform_ball_bounds hkn
  exact ⟨C,hC,fun x R hR _ hu hn => h x R hR (input_ball hk (by positivity) hu hn)⟩

end TW2
