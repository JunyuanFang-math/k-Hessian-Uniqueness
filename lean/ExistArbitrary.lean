import ExistModel
import ExistDensity

/-! The final approximation requires bounded solutions on the original
domain only for smooth, nonnegative, compactly supported data. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω : Set (Point n)}

def dataMeasure (Ω : Set (Point n)) (f : Point n → ℝ) : Measure Ω :=
  (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val))

/-- Local solvability with continuous traces. The neighborhoods in the
proof in the manuscript are interior balls. -/
def PatchDirichlet (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ x : Ω, ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧ IsCompact (closure R) ∧
    ∀ f : Point n → ℝ, ContDiff ℝ ∞ f → (∀ z, 0 ≤ f z) →
    ∀ w : Ω → ℝ, Continuous w → ∃ p : patch R → ℝ,
      Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = dataMeasure (patch R) f ∧
      Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0)

def SmoothDirichlet (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ f : Point n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
    (∀ x, 0 ≤ f x) → ∃ v : FieldOn Ω, Phi k v ∧ ZeroTrace v ∧
      (∃ C : ℝ, ∀ x, (↑(-C) : EReal) ≤ v x ∧ v x ≤ ↑C) ∧
      hessianMeasure k v = dataMeasure Ω f

theorem data_finite (ho : Hyperconvex k Ω) {f : Point n → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) : IsFiniteMeasure (dataMeasure Ω f) := by
  let _ := FixedDomain.volume_finite ho
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  constructor
  rw [dataMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C)
    (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x.val)))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem bounded_member {u : FieldOn Ω} (hu : Phi k u) (hz : ZeroTrace u)
    (hb : ∃ C : ℝ, ∀ x, (↑(-C) : EReal) ≤ u x ∧ u x ≤ ↑C)
    (hm : hessianMeasure k u univ ≠ ⊤) : BoundaryClass k (hessianMeasure k) u := by
  refine ⟨hu,fun _ => u,fun _ => ⟨hu,hz,hb⟩,?_,_,hm,fun _ => le_rfl⟩
  intro K _
  simp

/-- Part (ii) of Theorem 1.4 from the intermediate smooth-data lemma.
The mass bound, local weak limit, and the solution for the limit are
all constructed in the proof. -/
theorem existence_of_smooth (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hs : SmoothDirichlet k Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ := by
  obtain ⟨f,hf,hm,hl⟩ := density_approx ho.1 μ
  choose v hv hz hb he using fun i =>
    hs (f i) (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2
  have hM (i : ℕ) : hessianMeasure k (v i) univ ≤ μ univ := by
    rw [he i]
    exact hm i
  have hclass (i : ℕ) := bounded_member (hv i) (hz i) (hb i)
    ((hM i).trans_lt (measure_lt_top μ _)).ne
  obtain ⟨u,hu,heq,huq,_⟩ := stability_1_3 hk hkn ho hclass
    ⟨μ univ,measure_ne_top _ _,hM⟩ (μ := μ) (by
      intro ψ hψ hK
      simp_rw [he]
      exact hl ψ hψ hK)
  exact ⟨u,⟨hu,heq⟩,fun w hw => huq w hw.1 hw.2⟩

end Hessian.Verified
