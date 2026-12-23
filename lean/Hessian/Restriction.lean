import Hessian.Model

/-! Restricting the viscosity tests and volume to an open patch of Ω. -/
open MeasureTheory Set Filter Topology
namespace Hessian.Restriction
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

def patch (R : Set Ω) : Set (Point n) := Subtype.val '' interior R

theorem patch_subset (R : Set Ω) : patch R ⊆ Ω := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

def inc (R : Set Ω) : patch R → Ω := inclusion (patch_subset R)

theorem isOpen (hΩ : IsOpen Ω) (R : Set Ω) : IsOpen (patch R) :=
  hΩ.isOpenMap_subtype_val _ isOpen_interior

theorem embedding (hΩ : IsOpen Ω) (R : Set Ω) : IsOpenEmbedding (inc R) :=
  hΩ.isOpenEmbedding_subtypeVal.of_comp (inc R) (isOpen hΩ R).isOpenEmbedding_subtypeVal

theorem range_inc (R : Set Ω) : range (inc R) = interior R := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, he⟩ := y.property
    exact (show z = inc R y from Subtype.ext he) ▸ hz
  · exact fun hx => ⟨⟨x.val, x, hx, rfl⟩, rfl⟩

theorem volume_map (hΩ : IsOpen Ω) (R : Set Ω) :
    (dx (patch R)).map (inc R) = (dx Ω).restrict (interior R) := by
  have hi := (embedding hΩ R).measurableEmbedding
  have hval := hΩ.isOpenEmbedding_subtypeVal.measurableEmbedding
  have he : Measure.comap (inc R) (dx Ω) = dx (patch R) :=
    Measure.comap_comap (f := inc R) (g := (Subtype.val : Ω → Point n))
      (fun _ hs => hi.measurableSet_image' hs) hval.injective
      (fun _ hs => hval.measurableSet_image' hs) volume
  rw [← he, hi.map_comap, range_inc]

/-- An open inclusion preserves the local quadratic contact condition. -/
theorem admissible (hΩ : IsOpen Ω) (R : Set Ω) (hu : Phi k u) : Phi k (u ∘ inc R) := by
  have hi := embedding hΩ R
  refine ⟨hu.upper.comp hi.continuous, fun x => hu.noTop _, ?_, ?_⟩
  · intro U hU hne
    obtain ⟨_, ⟨x, hx, rfl⟩, hfin⟩ :=
      hu.proper _ (hi.isOpenMap U hU) (hne.image (inc R))
    exact ⟨x, hx, hfin⟩
  · intro x c p A hA ht
    refine hu.test (inc R x) c p A hA ⟨ht.1, ?_⟩
    rw [← hi.map_nhds_eq, eventually_map]
    exact ht.2

end Hessian.Restriction
