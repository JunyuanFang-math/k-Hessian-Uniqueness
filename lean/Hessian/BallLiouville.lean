import Hessian.LipDirect
import Hessian.UnitDirichlet
import Hessian.GradientLocal
import Hessian.BallMass
import Hessian.PairMass
import Hessian.BallMollify
import Hessian.BallWeak
import Hessian.BallStrong
import Hessian.SpaceRules
import Hessian.SpaceLaws
import Hessian.SpaceBackground

/-! Lemma 4.3 and the whole-space inputs of Section 4. -/
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

/-- The real representatives, pole sets and measures used by the zoom argument. -/
theorem entire (hk : 1 ≤ k) (hkn : k ≤ N) :
    Locality.EntireInputs (volume : Measure Y) (realAdmissible k)
      (realMeasure k) (realPoles k) (admissible k) (spaceMeasure k) :=
  ⟨space_rules hk hkn,space_background hk hkn,space_smul,real_translate,real_lift,
    real_represent hk,space_recovery hk,space_zero hk hkn,strong_zero hk hkn⟩

variable [DecidableEq ι]

theorem ball_inputs (hk : 2 ≤ k) (hkn : k ≤ N) (B : ClassicalBall ι k) :
    BallInputs (ι := Unit ⊕ ι) k (realMeasure k) (realAdmissible k) := by
  have hk' : 1 ≤ k := by omega
  refine ⟨Liouville.Euclidean.comparison hk' hkn,
    Or.inr ⟨B.dirichlet hk',pair_mass hk hkn⟩,ball_mass hk hkn,
    Gradient.gradient hk hkn,?_,?_⟩
  · intro f hf
    exact ball_mollify hk' hkn (representative_spec hf).1 (representative_spec hf).2
  · intro f hf m hm
    exact ball_weak hk' hkn (representative_spec hf).1 (representative_spec hf).2 hm

omit [DecidableEq ι] in
/-- Recover the constant at every point, including initially possible poles. -/
theorem constant_of_real (hk : 1 ≤ k) {b : FieldOn Y} {f : Y → ℝ}
    (hb : realizes k f b) {c : ℝ} (he : ∀ᵐ y ∂volume, f y = c) :
    ∀ y, b y = (c : EReal) := by
  have h : admissible k (fun _ : Y => (c : EReal)) := by
    have ha := Locality.add_constant (k := k) (Locality.zero_admissible
      (isOpen_univ (X := Point N))) c
    simpa only [admissible,Function.comp_def,zero_add] using ha
  have eq : b =ᵐ[volume] (fun _ : Y => (c : EReal)) := by
    filter_upwards [he,hb.2] with y hy hby
    exact hby.trans (congrArg _ hy)
  exact congrFun (le_antisymm (space_recovery hk hb.1 h eq.le)
    (space_recovery hk h hb.1 eq.symm.le))

/-- Lemma 4.3 on the admissible class by the direct local comparison proof. -/
theorem lemma_4_2 (hk : 2 ≤ k) (hkn : k ≤ N)
    {u : FieldOn Y} (hu : admissible k u) (hz : spaceMeasure k u = 0)
    (hg : Tendsto (fun R : ℝ => Liouville.mean volume (fun y => (u y).toReal) R / R)
      atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ y, u y = (c : EReal) := by
  have hk' : 1 ≤ k := by omega
  have E := space_rules hk' hkn
  have hf : realizes k (fun y => (u y).toReal) u := by
    refine ⟨hu,?_⟩
    filter_upwards [E.finite hu] with y hy
    exact (EReal.coe_toReal (E.noTop hu y) hy).symm
  have hzero := (real_represent hk' hu hf.2).trans hz
  obtain ⟨c,hc⟩ := Perron.direct hk hkn
    (show realAdmissible k _ from ⟨u,hf⟩) hzero hg
  exact ⟨c,constant_of_real hk' hf hc⟩

/-- Lemma 4.3 on the actual admissible class, conditional on the smooth
unit-ball Dirichlet problem with right-hand side one. -/
theorem lemma_4_2_classical (hk : 2 ≤ k) (hkn : k ≤ N) (B : ClassicalBall ι k)
    {u : FieldOn Y} (hu : admissible k u) (hz : spaceMeasure k u = 0)
    (hg : Tendsto (fun R : ℝ => Liouville.mean volume (fun y => (u y).toReal) R / R)
      atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ y, u y = (c : EReal) := by
  have hk' : 1 ≤ k := by omega
  have E := space_rules hk' hkn
  have hf : realizes k (fun y => (u y).toReal) u := by
    refine ⟨hu,?_⟩
    filter_upwards [E.finite hu] with y hy
    exact (EReal.coe_toReal (E.noTop hu y) hy).symm
  have hzero := (real_represent hk' hu hf.2).trans hz
  obtain ⟨c,hc⟩ := (ball_inputs hk hkn B).liouville hk' (ConeAddition.mixed hkn)
    (show realAdmissible k _ from ⟨u,hf⟩) hzero hg
  exact ⟨c,constant_of_real hk' hf hc⟩

end Hessian.Reg
