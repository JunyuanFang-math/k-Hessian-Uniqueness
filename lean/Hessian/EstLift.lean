import Hessian.EstCompareWeight
import Hessian.EstUniform
import Hessian.EstTransfer

/-! The domain and the two interior windows used in the weighted comparison. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {a b : ℕ → FieldOn D} {f g : FieldOn D}

open TW2Bridge
variable {U V : Set (TW2.Space n)} {χ : Point n → ℝ} {δ : ℝ}


lemma smooth_window (hU : TW2.Interior U (coord n ⁻¹' D))
    {w : Point n → ℝ} (hw : ContDiff ℝ 2 w)
    (ha : ∀ x ∈ chart D ⁻¹' closure U, closedCone k (hessian w x.val)) :
    TW2.SmoothK k U (w ∘ coord n) := by
  refine ⟨(hw.comp (coord n).contDiff).contDiffOn,fun x hx => ?_⟩
  rw [hess_comp,cone_iff]
  refine ⟨?_,ha ⟨coord n x,hU.sub hx⟩ (by simpa [chart] using subset_closure hx)⟩
  ext i l
  exact hw.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma smooth_weights (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (hU : TW2.Interior U (coord n ⁻¹' D))
    (ha : Decreases k a f) (hn : ∀ x, 0 ≤ f x) :
    ∃ L : ℝ, ∀ i, ∃ w : ℕ → Point n → ℝ, (∀ l, ContDiff ℝ 2 (w l)) ∧
      (∀ l, TW2.SmoothK k U (w l ∘ coord n)) ∧
      (∀ l, ∀ x ∈ U, 0 ≤ (w l ∘ coord n) x ∧ (w l ∘ coord n) x ≤ L) ∧
      ∀ l, ∀ x ∈ chart D ⁻¹' closure U, (a i x).toReal ≤ w l x.val ∧
        w l x.val ≤ (a i x).toReal + tol l := by
  have hK := chart_compact hD hU.compact hU.inside
  obtain ⟨B,hB⟩ := hK.bddAbove_image
    (finite_cont (ha.admissible 0) (ha.cont 0) (ha.finite 0)).continuousOn
  refine ⟨B+1,fun i => ?_⟩
  choose w hw he using fun l =>
    uniform_above hk hkn hD (ha.admissible i) (ha.cont i) (ha.finite i) hK (tol_pos l)
  refine ⟨w,hw,fun l => smooth_window hU (hw l) (fun x hx => (he l x hx).1),?_,
    fun l x hx => (he l x hx).2⟩
  intro l y hy
  let x : D := ⟨coord n y,hU.sub hy⟩
  have hx : x ∈ chart D ⁻¹' closure U := by simpa [chart,x] using subset_closure hy
  have h₁ : (a i x).toReal ≤ (a 0 x).toReal :=
    EReal.toReal_le_toReal (ha.mono (Nat.zero_le i) x) (ha.finite i x) ((ha.admissible 0).noTop x)
  have h₂ : (a 0 x).toReal ≤ B := hB ⟨x,hx,rfl⟩
  have h₃ : tol l ≤ 1 := by simpa [tol] using tol_anti.antitone (Nat.zero_le l)
  exact ⟨(EReal.toReal_nonneg ((hn x).trans (ha.limit_le i x))).trans (he l x hx).2.1,
    (he l x hx).2.2.trans (add_le_add (h₁.trans h₂) h₃)⟩

end Hessian.Locality
