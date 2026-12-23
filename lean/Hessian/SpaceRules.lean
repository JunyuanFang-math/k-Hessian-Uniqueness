import Hessian.RegZoom
import Hessian.TW2Graph
import Hessian.Quadratic

/-! Local weak continuity, order properties and the zero solution in
the Euclidean coordinates of the rescaling argument. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Reg
open Conditional
variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

/-- Local L¹ convergence survives the change of coordinates. -/
theorem space_pull_l1 {a : ℕ → FieldOn Y} {f : FieldOn Y} (hl : LocalL1 volume a f) :
    LocalL1 (dx D) (fun i => a i ∘ spaceChart ι) (f ∘ spaceChart ι) := by
  intro K hK
  let e := spaceChart ι
  have he := hK.image e.continuous
  refine (hl _ he).congr' (Eventually.of_forall fun i => ?_)
  rw [← ((space_volume ι).restrict_preimage he.measurableSet).map_eq,
    e.measurableEmbedding.lintegral_map, preimage_image_eq K e.injective]
  rfl

/-- Full local weak convergence for entire admissible functions. -/
theorem space_continuity (hk : 1 ≤ k) (hkn : k ≤ N) {a : ℕ → FieldOn Y} {f : FieldOn Y}
    (ha : ∀ i, admissible k (a i)) (hf : admissible k f) (hl : LocalL1 volume a f) :
    LocalWeak (fun i => spaceMeasure k (a i)) (spaceMeasure k f) := by
  have hw := HasHessian.localWeak isOpen_univ
    (fun i => hessian_graph hk hkn isOpen_univ (show Phi k (a i ∘ spaceChart ι) from ha i))
    (hessian_graph hk hkn isOpen_univ (show Phi k (f ∘ spaceChart ι) from hf)) (space_pull_l1 hl)
  constructor
  · intro K hK
    simp only [spaceMeasure, (spaceChart ι).measurableEmbedding.map_apply]
    exact hw.1 _ ((spaceChart ι).isCompact_preimage.mpr hK)
  · intro U hU
    simp only [spaceMeasure, (spaceChart ι).measurableEmbedding.map_apply]
    exact hw.2 _ (hU.preimage (spaceChart ι).continuous)

/-- The Euclidean representatives inherit the local laws from the graph. -/
theorem space_rules (hk : 1 ≤ k) (hkn : k ≤ N) :
    Locality.Rules (admissible (ι := ι) k) (spaceMeasure k) volume := by
  let e := spaceChart ι
  have graph {v : FieldOn D} (hv : Phi k v) := hessian_graph hk hkn isOpen_univ hv
  constructor
  · intro f hf
    have h := (graph (v := f ∘ e) hf).admissible.upper.comp e.symm.continuous
    simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using h
  · intro f hf x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (graph (v := f ∘ e) hf).admissible.noTop y
  · intro f hf
    rw [← (space_volume ι).map_eq,e.measurableEmbedding.ae_map_iff]
    exact (graph (v := f ∘ e) hf).finiteAE
  · intro f hf
    let _ := (graph (v := f ∘ e) hf).radon.1
    constructor
    intro K hK
    rw [spaceMeasure,e.measurableEmbedding.map_apply]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  · intro f g hf hg
    exact (show Phi k (f ∘ e) from hf).maximum hg
  · intro f hf i
    have hh : Phi k (f ∘ e) := hf
    refine ⟨Locality.add_constant hh _,?_⟩
    exact congrArg (fun μ : Measure D => μ.map e)
      (Locality.translation isOpen_univ graph hh (-stepSize i))
  · intro a f ha hf hl
    exact (space_continuity hk hkn ha hf hl).1

/-- The zero function has zero Hessian measure in these coordinates. -/
theorem space_zero (hk : 1 ≤ k) (hkn : k ≤ N) :
    admissible k (0 : FieldOn Y) ∧ spaceMeasure k (0 : FieldOn Y) = 0 := by
  refine ⟨Locality.zero_admissible isOpen_univ, ?_⟩
  have h := Quadratic.measure_eq (Ω := D) isOpen_univ
    (hessian_graph hk hkn isOpen_univ) (le_refl (0 : ℝ)) 0
  have hz : liftField (fun x : D => Quadratic.q 0 0 x.val) = 0 := by
    funext x
    simp [liftField, Quadratic.q]
  rw [hz] at h
  have h0 : hessianMeasure k (0 : FieldOn D) = 0 := by
    simpa [zero_pow (by omega : k ≠ 0)] using h
  change (hessianMeasure k (0 : FieldOn D)).map (spaceChart ι) = 0
  rw [h0, Measure.map_zero]

end Hessian.Reg
