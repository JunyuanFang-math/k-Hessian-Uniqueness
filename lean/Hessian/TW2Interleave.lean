import Hessian.TW2Goals

/-!
# Independence of the smooth approximation

We adapt the interleaving argument of Trudinger and Wang, Hessian measures II,
to the project's compact and open set formulation of local weak convergence.
-/

open MeasureTheory Set Filter
namespace Hessian.TW2

variable {n k : ℕ} {Ω : Set (Point n)}

/-- Each approximating sequence has a Radon limit. The limit here is allowed
to depend on the sequence. -/
def SmoothLimit (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ {u : FieldOn Ω}, Phi k u → ∀ w, Approximates k u w →
    ∃ μ, Radon μ ∧ LocalWeak (fun i => smoothMeasure k Ω (w i)) μ

private def interleave (p q : ℕ → Point n → ℝ) (i : ℕ) :=
  if i % 2 = 0 then p i else q i

private theorem interleaved {u : FieldOn Ω} {p q : ℕ → Point n → ℝ}
    (hp : Approximates k u p) (hq : Approximates k u q) :
    Approximates k u (interleave p q) := by
  constructor
  · intro K hK
    refine ((hp.1 K hK).if' (p := fun i => i % 2 = 0) (hq.1 K hK)).congr' ?_
    refine Eventually.of_forall fun i => ?_
    dsimp only [interleave]
    split <;> rfl
  · intro K hK
    filter_upwards [hp.2 K hK, hq.2 K hK] with i hi hj
    unfold interleave
    split
    · exact hi
    · exact hj

/-- The even and odd subsequences of the combined sequence identify both
limits with the same Radon measure. -/
theorem smoothLimit_to_graph (hΩ : IsOpen Ω) (ha : Approximation k Ω)
    (hs : SmoothLimit k Ω) : GraphExists k Ω := by
  let _ := hΩ.locallyCompactSpace
  intro u hu
  obtain ⟨hf, hi, p, hp⟩ := ha hu
  obtain ⟨μ, hμ, hpμ⟩ := hs hu p hp
  refine ⟨μ, hu, hf, hi, hμ, ⟨p, hp⟩, fun q hq => ?_⟩
  obtain ⟨ν, hν, hqν⟩ := hs hu q hq
  obtain ⟨τ, hτ, hl⟩ := hs hu _ (interleaved hp hq)
  have even : StrictMono (fun i : ℕ => 2 * i) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have odd : StrictMono (fun i : ℕ => 2 * i + 1) :=
    fun _ _ h => Nat.succ_lt_succ (even h)
  have ep : μ = τ := by
    refine (hpμ.subsequence even).unique ?_ hμ hτ
    simpa [Function.comp_def, interleave] using hl.subsequence even
  have eq : ν = τ := by
    refine (hqν.subsequence odd).unique ?_ hν hτ
    simpa [Function.comp_def, interleave] using hl.subsequence odd
  rw [ep, ← eq]
  exact hqν

end Hessian.TW2
