import Hessian.RegZoom
import Hessian.SpaceDecreasing
import Hessian.EstOrder
import Hessian.ApproxOpen

/-! Whole-space locality for the measures in the rescaled coordinates of
Section 4. The chart carries the decreasing approximation, open-set
locality and weighted convergence from the established graph. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional Locality
variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

theorem space_decreasing (hk : 1 ≤ k) (hkn : k ≤ N) {f : FieldOn Y}
    (hf : admissible k f) : ∃ a, GlobalApprox (admissible k) a f := by
  let e := spaceChart ι
  obtain ⟨v,_,ha⟩ := whole_decreasing hk hkn (show Phi k (f ∘ e) from hf)
  let a := fun i (x : D) => (v i x.val : EReal)
  refine ⟨fun i => a i ∘ e.symm, ?_, fun i => (ha.cont i).comp e.symm.continuous,
    fun i y => ha.finite i (e.symm y), fun _ _ h y => ha.mono h (e.symm y), ?_⟩
  · intro i
    change Phi k (a i ∘ e.symm ∘ e)
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply, a] using ha.admissible i
  · intro y
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply, a] using ha.limit (e.symm y)

private theorem pull_decreases {a : ℕ → FieldOn Y} {f : FieldOn Y}
    (ha : GlobalApprox (admissible k) a f) :
    Decreases k (fun i => a i ∘ spaceChart ι) (f ∘ spaceChart ι) :=
  ⟨ha.admissible, fun i => (ha.cont i).comp (spaceChart ι).continuous,
    fun i x => ha.finite i (spaceChart ι x),
    fun _ _ h x => ha.mono h (spaceChart ι x), fun x => ha.limit (spaceChart ι x)⟩

private theorem weighted_chart (f g : FieldOn Y) {S : Set Y} (hS : MeasurableSet S) :
    (spaceMeasure k g).withDensity (fun y => (f y).toENNReal) S =
      (hessianMeasure k (g ∘ spaceChart ι)).withDensity
        (fun x => (f (spaceChart ι x)).toENNReal) (spaceChart ι ⁻¹' S) := by
  have he := (spaceChart ι).measurableEmbedding
  rw [withDensity_apply _ hS, spaceMeasure, he.restrict_map, he.lintegral_map,
    withDensity_apply _ (hS.preimage he.measurable)]

theorem space_weighted (hk : 1 ≤ k) (hkn : k ≤ N)
    {a b : ℕ → FieldOn Y} {f g : FieldOn Y} (hf : admissible k f) (hg : admissible k g)
    (ha : GlobalApprox (admissible k) a f) (hb : GlobalApprox (admissible k) b g)
    (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ K : Set Y, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal)) :
    LocalWeak (fun i => (spaceMeasure k (b i)).withDensity (fun x => (a i x).toENNReal))
      ((spaceMeasure k g).withDensity (fun x => (f x).toENNReal)) := by
  have hw : TW3 k (hessianMeasure (Ω := (univ : Set (Point N))) k) :=
    weighted_limit hk hkn isOpen_univ
    (fun h => hessian_graph hk hkn isOpen_univ h)
  have hbd (K : Set D) (hK : IsCompact K) :
      ∃ C : ℝ, ∀ x ∈ K, (f ∘ spaceChart ι) x ≤ (C : EReal) := by
    obtain ⟨C,hC⟩ := hc _ (hK.image (spaceChart ι).continuous)
    exact ⟨C,fun x hx => hC _ (mem_image_of_mem _ hx)⟩
  have ht := hw hf hg (pull_decreases ha) (pull_decreases hb)
    (fun x => hn (spaceChart ι x)) hbd
  constructor
  · intro K hK
    simp only [weighted_chart _ _ hK.measurableSet]
    exact ht.1 _ ((spaceChart ι).isCompact_preimage.mpr hK)
  · intro U hU
    simp only [weighted_chart _ _ hU.measurableSet]
    exact ht.2 _ (hU.preimage (spaceChart ι).continuous)

theorem space_open (hk : 1 ≤ k) (hkn : k ≤ N)
    {f g : FieldOn Y} (hf : admissible k f) (hg : admissible k g)
    {U : Set Y} (ho : IsOpen U) (he : EqOn f g U) :
    (spaceMeasure k f).restrict U = (spaceMeasure k g).restrict U := by
  have heq : EqOn (f ∘ spaceChart ι) (g ∘ spaceChart ι) (spaceChart ι ⁻¹' U) :=
    fun _ hx => he hx
  have h := Approx.graph_open_local hkn isOpen_univ
    (hessian_graph hk hkn isOpen_univ hf) (hessian_graph hk hkn isOpen_univ hg)
    (ho.preimage (spaceChart ι).continuous) heq
  rw [spaceMeasure,spaceMeasure,(spaceChart ι).measurableEmbedding.restrict_map,
    (spaceChart ι).measurableEmbedding.restrict_map,h]

/-- The locality and weighted convergence required on all of Euclidean
space use no assumptions in addition to the dimension range. -/
theorem space_background (hk : 1 ≤ k) (hkn : k ≤ N) :
    EntireBackground (admissible (ι := ι) k) (spaceMeasure k) where
  approx := space_decreasing hk hkn
  exp := fun hf => admissible_exp hf (zero_admissible isOpen_univ)
  open_eq := fun hf hg _ _ _ ho he => space_open hk hkn hf hg ho he
  tw3 := space_weighted hk hkn

end Hessian.Reg
