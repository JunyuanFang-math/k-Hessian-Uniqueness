import Hessian.LipCost

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
theorem roof_max (R M J : ℝ) {h : Y → ℝ} (hh : Continuous h)
    (x y : Y) (hy : y ∈ closedBall 0 (2*R)) :
    ∃ z ∈ closedBall (0 : Y) (2*R),
      IsMaxOn (fun t => h t - cost R M J x (dist t x)) (closedBall 0 (2*R)) z ∧
      roof R M J h x = h z - cost R M J x (dist z x) := by
  let g := fun t => h t - cost R M J x (dist t x)
  have hc : Continuous g := by unfold g cost; fun_prop
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall 0 (2*R)).exists_isMaxOn ⟨y,hy⟩ hc.continuousOn
  refine ⟨z,hz,hm,?_⟩
  exact (show IsGreatest (g '' closedBall 0 (2*R)) (g z) from
    ⟨mem_image_of_mem g hz,by rintro _ ⟨w,hw,rfl⟩; exact hm hw⟩).csSup_eq

omit [DecidableEq ι] in
theorem le_roof (R M J : ℝ) {h : Y → ℝ} (hh : Continuous h) (x y : Y)
    (hy : y ∈ closedBall 0 (2*R)) : h y - cost R M J x (dist y x) ≤ roof R M J h x := by
  obtain ⟨_,_,hm,he⟩ := roof_max R M J hh x y hy
  exact (hm hy).trans_eq he.symm

end Hessian.Reg.Perron
