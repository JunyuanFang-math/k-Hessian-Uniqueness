import Hessian.RegZoom

/-! A real volume representative determines a unique entire admissible
field. In particular, the values of its real version on a null set do not
enter the definition of the poles or that of the Hessian measure. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Hessian.Reg
open Conditional

variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι

def realizes (k : ℕ) (f : Y → ℝ) (b : FieldOn Y) : Prop :=
  admissible k b ∧ ∀ᵐ y ∂volume, b y = (f y : EReal)

def realAdmissible (k : ℕ) (f : Y → ℝ) : Prop := ∃ b, realizes k f b

/-- The fallback value outside the admissible class makes the map total. -/
def representative (k : ℕ) (f : Y → ℝ) : FieldOn Y :=
  if h : realAdmissible k f then h.choose else 0

def realMeasure (k : ℕ) (f : Y → ℝ) : Measure Y :=
  spaceMeasure k (representative k f)

def realPoles (k : ℕ) (f : Y → ℝ) : Set Y :=
  {y | representative k f y = ⊥}

theorem representative_spec {f : Y → ℝ} (hf : realAdmissible k f) :
    realizes k f (representative k f) := by
  rw [representative, dite_eq_left hf]
  exact hf.choose_spec

theorem space_recovery (hk : 1 ≤ k) {u v : FieldOn Y}
    (hu : admissible k u) (hv : admissible k v)
    (he : ∀ᵐ y ∂volume, u y ≤ v y) : u ≤ v := by
  have h : u ∘ spaceChart ι ≤ v ∘ spaceChart ι :=
    Approx.representatives hk isOpen_univ hu hv ((space_volume ι).quasiMeasurePreserving.ae he)
  intro y
  obtain ⟨x,rfl⟩ := (spaceChart ι).surjective y
  exact h x

theorem representative_eq (hk : 1 ≤ k) {f : Y → ℝ} {b : FieldOn Y}
    (hb : realizes k f b) : representative k f = b := by
  have h := representative_spec (k := k) (f := f) ⟨b,hb⟩
  have he : representative k f =ᵐ[volume] b := by
    filter_upwards [h.2,hb.2] with y hy hz
    exact hy.trans hz.symm
  exact le_antisymm (space_recovery hk h.1 hb.1 he.le) (space_recovery hk hb.1 h.1 he.symm.le)

end Hessian.Reg
