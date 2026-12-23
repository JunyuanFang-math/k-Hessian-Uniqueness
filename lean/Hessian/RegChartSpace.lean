import Hessian.RegChart
import Hessian.RegPole

/-! Identification of the whole coordinate domain with the Euclidean space
of the tensor estimates in Section 3. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Reg
open ClassicalBounds Conditional

def spaceChart (ι : Type*) [Fintype ι] :
    (Set.univ : Set (Point (Fintype.card (Unit ⊕ ι)))) ≃ₜ Space ι :=
  (whole _).symm.trans (changeBasis ι).toHomeomorph

theorem space_volume (ι : Type*) [Fintype ι] :
    MeasurePreserving (spaceChart ι) (dx Set.univ) volume :=
  (changeBasis ι).measurePreserving.comp
    (MeasurePreserving.symm (whole _).toMeasurableEquiv (whole_volume _))

end Hessian.Reg
