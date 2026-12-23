import Hessian.RegRadial
import Hessian.RegChartSpace
import Hessian.EstClassical

/-! Transport the radial regularization to the coordinates of the descent. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Hessian.Reg
open ClassicalBounds Conditional
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "Y" => Space ι
local notation "X" => TW2.Space (Fintype.card (Unit ⊕ ι))
local notation "Ω" => (Set.univ : Set (Point (Fintype.card (Unit ⊕ ι))))

/-- Whole-space admissibility in the orthonormal coordinates of Lemma 3.1. -/
def admissible (k : ℕ) (b : FieldOn (Space ι)) : Prop :=
  Phi k (b ∘ spaceChart ι)

theorem smooth_ae (hk : 1 ≤ k) (hkn : k ≤ N) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal))
    (hn : ∀ᵐ y ∂volume, f y < 0) :
    LocallyIntegrable f volume ∧ ∃ u : ℕ → Y → ℝ, (∀ m, good k (u m)) ∧ Antitone u ∧
      ∀ᵐ y ∂volume, Tendsto (fun m => u m y) atTop (𝓝 (f y)) := by
  let e := changeBasis ι
  let U := b ∘ spaceChart ι
  have eq (x : X) : U (whole N x) = b (e x) := by
    simp only [U, spaceChart, Homeomorph.trans_apply, Function.comp_apply,
      Homeomorph.symm_apply_apply]
    rfl
  have hU : Phi k U := hb
  have he' : ∀ᵐ x ∂volume, U (whole N x) = ((f ∘ e) x : EReal) := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae he] with x hx
    exact (eq x).trans hx
  have hi := integrable hk hU he'
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight N
  have hn' : ∀ᵐ x ∂volume, (f ∘ e) x < 0 := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae hn] with x hx
    exact hx
  have hmass : 0 < mass N r := hm
  have hall := radial_approximation (f := f ∘ e) hk hkn hU he' hn' hr hr1 hmass
  obtain ⟨hs,ha,hl⟩ := hall
  let a := radial r (f ∘ e)
  let v := fun m => a m ∘ e.symm
  refine ⟨?_,v,?_,fun _ _ h y => ha h (e.symm y),?_⟩
  · apply locallyIntegrable_iff.mpr
    intro K hK
    have ht := (e.measurePreserving.integrableOn_image e.toHomeomorph.measurableEmbedding
      (f := f)).mpr (hi.integrableOn_isCompact (e.toHomeomorph.isCompact_preimage.mpr hK))
    rw [show e.toHomeomorph ⁻¹' K = e ⁻¹' K by rfl, image_preimage_eq _ e.surjective] at ht
    exact ht
  · intro m
    refine ⟨((hs m).1.of_le (by simp)).comp e.symm.contDiff,
      fun y => (hs m).2.1 (e.symm y), ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change Chain.Admissible k (pull (ClassicalBounds.H (v m) (changeBasis ι x)))
    rw [← changeBasis_H, show v m ∘ changeBasis ι = a m by
      funext z; exact congrArg (a m) (e.symm_apply_apply z)]
    exact (TW2Bridge.cone_iff _ _).mp ((hs m).2.2 x)
  · filter_upwards [he] with y hy
    have h := hl (e.symm y)
    rw [eq, LinearIsometryEquiv.apply_symm_apply, hy] at h
    exact EReal.tendsto_coe.mp h

variable {A : (Space ι → ℝ) → Prop} {H : (Space ι → ℝ) → Measure (Space ι)}
    {P : (Space ι → ℝ) → Set (Space ι)} {M : FieldOn (Space ι) → Measure (Space ι)}

theorem regularize (hk : 1 ≤ k) (hkn : k ≤ N)
    (E : Locality.EntireInputs volume A H P (admissible k) M) :
    Regularization k A P := by
  have hae : AERegularization k A := by
    intro f hf _ hn
    obtain ⟨b,hb,he,_⟩ := E.lift hf
    exact smooth_ae hk hkn hb he hn
  intro f hf mf hn
  exact hae.regularization hk E hf mf hn

end Hessian.Reg
