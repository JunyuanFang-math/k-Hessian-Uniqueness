import Hessian.SpaceLift
import Hessian.EstOrder
import Hessian.Homogeneity
import Hessian.Integration
import Hessian.ApproxLocalization
import Hessian.EstAddition
import Hessian.TW2Graph

/-! The measure and pole set of a whole-space limit in Section 4.
The scaling, shift and congruence laws follow from the corresponding
facts for viscosity representatives. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional

variable {n k : ℕ} {Ω : Set (Point n)}

/-- Locality through the graph on relatively compact patches. -/
theorem coordinate_locality (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    Locality.Background k Ω (hessianMeasure k) := by
  let _ := hΩ.locallyCompactSpace
  refine Locality.background_of_patches hk hkn hΩ (hessian_graph hk hkn hΩ) ?_
  intro K hK
  obtain ⟨R,hR,hKR,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  have ho := Restriction.isOpen hΩ R
  exact ⟨R,hR,hKR,hessianMeasure k,hessian_graph hk hkn ho,
    Locality.weighted_limit hk hkn ho (hessian_graph hk hkn ho)⟩

/-- No chart or information about common poles is required for these laws. -/
theorem coordinate_calculus (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    Calculus k Ω (hessianMeasure k) := by
  have hg : ∀ {u : FieldOn Ω}, Phi k u → HasHessian k u (hessianMeasure k u) :=
    hessian_graph hk hkn hΩ
  refine Locality.calculus (coordinate_locality hk hkn hΩ) hΩ hg ?_
    (Approx.representatives hk hΩ) (Addition.addition hk hkn hΩ hg)
    (Integration.balance hk hkn hΩ hg)
  intro _ _ hv hu
  exact HasHessian.localWeak hΩ (fun i => hg (hv i)) (hg hu)

variable {ι : Type*} [Fintype ι]
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

theorem real_lift {f : Y → ℝ} (hf : realAdmissible k f) :
    ∃ b, admissible k b ∧ (∀ᵐ y ∂volume, b y = (f y : EReal)) ∧
      realPoles k f = {y | b y = ⊥} :=
  ⟨representative k f, (representative_spec hf).1, (representative_spec hf).2, rfl⟩

theorem real_represent (hk : 1 ≤ k) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal)) :
    realMeasure k f = spaceMeasure k b := by
  rw [realMeasure, representative_eq hk (show realizes k f b from ⟨hb,he⟩)]

theorem space_smul {b : FieldOn Y} (hb : admissible k b) (t : ℝ) (ht : 0 < t) :
    admissible k (fun x => (t : EReal) * b x) :=
  (show Phi k (b ∘ spaceChart ι) from hb).positive_multiple ht

theorem real_homogeneous (hk : 1 ≤ k) (hkn : k ≤ N) {f : Y → ℝ}
    (hf : realAdmissible k f) (t : ℝ) (ht : 0 < t) :
    realMeasure k (fun y => t * f y) = ENNReal.ofReal (t^k) • realMeasure k f := by
  obtain ⟨b,hb,he⟩ := hf
  have he' : ∀ᵐ y ∂volume, (t : EReal) * b y = ↑(t * f y) := by
    filter_upwards [he] with y hy
    rw [hy, EReal.coe_mul]
  have hs := Homogeneity.scale isOpen_univ (coordinate_calculus hk hkn isOpen_univ)
    (show Phi k (b ∘ spaceChart ι) from hb) ht
  rw [real_represent hk (space_smul hb t ht) he', real_represent hk hb he,
    ENNReal.ofReal_pow ht.le, spaceMeasure, spaceMeasure]
  exact (congrArg (Measure.map (spaceChart ι)) hs).trans (Measure.map_smul _ (spaceChart ι).measurable.aemeasurable)

theorem realizes.translate {f : Y → ℝ} {b : FieldOn Y} (hb : realizes k f b) (d : ℝ) :
    realizes k (fun y => f y - d) (fun y => b y + ↑(-d)) := by
  refine ⟨Locality.add_constant (show Phi k (b ∘ spaceChart ι) from hb.1) (-d), ?_⟩
  filter_upwards [hb.2] with y hy
  rw [hy, sub_eq_add_neg, EReal.coe_add]

theorem real_translate {f : Y → ℝ} (hf : realAdmissible k f) (d : ℝ) :
    realAdmissible k (fun y => f y - d) :=
  ⟨_, (representative_spec hf).translate d⟩

/-- The shift law extends to all real functions because the class is
invariant under shifting in either direction. -/
theorem real_shift (hk : 1 ≤ k) (hkn : k ≤ N) (f : Y → ℝ) (d : ℝ) :
    realMeasure k (fun y => f y - d) = realMeasure k f := by
  by_cases hf : realAdmissible k f
  · obtain ⟨b,hb⟩ := hf
    have he := (hb.translate d)
    have h := Locality.translation isOpen_univ (hessian_graph hk hkn isOpen_univ)
      (show Phi k (b ∘ spaceChart ι) from hb.1) (-d)
    rw [real_represent hk he.1 he.2,real_represent hk hb.1 hb.2]
    exact congrArg (Measure.map (spaceChart ι)) h
  · have hn : ¬realAdmissible k (fun y => f y - d) := by
      intro h
      apply hf
      simpa using real_translate h (-d)
    simp only [realMeasure,representative,dite_eq_right hn,dite_eq_right hf]

theorem realizes.congr {f g : Y → ℝ} {b : FieldOn Y} (hb : realizes k f b)
    (he : f =ᵐ[volume] g) : realizes k g b := by
  refine ⟨hb.1, ?_⟩
  filter_upwards [hb.2,he] with y hy hy'
  rw [hy,hy']

theorem representative_congr (hk : 1 ≤ k) {f g : Y → ℝ} (he : f =ᵐ[volume] g) :
    representative k f = representative k g := by
  by_cases hf : realAdmissible k f
  · exact (representative_eq hk ((representative_spec hf).congr he)).symm
  · have hn : ¬realAdmissible k g := fun h => hf ⟨_,(representative_spec h).congr he.symm⟩
    simp only [representative,dite_eq_right hn,dite_eq_right hf]

theorem real_congr (hk : 1 ≤ k) (f g : Y → ℝ)
    (he : ∀ l, f =ᵐ[Zoom.balls volume l] g) : realMeasure k f = realMeasure k g :=
  congrArg (spaceMeasure k) (representative_congr hk (Locality.ae_of_balls he))

end Hessian.Reg
