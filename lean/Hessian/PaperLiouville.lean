import Hessian.BallLiouville

/-! Lemma 4.3 in the manuscript's viscosity class. The orthonormal change
of coordinates preserves each normalized integral, including the radius
in the sublinear growth hypothesis. -/
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Hessian.Verified
open ClassicalBounds Conditional Reg

variable {ι : Type*} [Fintype ι] {n k : ℕ}
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "Ω" => (univ : Set (Point n))

private theorem mean_change_basis (f : Space ι → ℝ) (R : ℝ) :
    Liouville.mean volume (f ∘ changeBasis ι) R = Liouville.mean volume f R := by
  let e := changeBasis ι
  have hp := e.measurePreserving.restrict_preimage
    (show MeasurableSet (ball (0 : Space ι) R) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at hp
  have hi := hp.integral_comp (G := ℝ) e.toHomeomorph.measurableEmbedding
  have hv : volume.real (ball (0 : TW2.Space N) R) = volume.real (ball (0 : Space ι) R) := by
    simpa only [setIntegral_one_eq_measureReal] using hi (fun _ => (1 : ℝ))
  simp only [Liouville.mean, Oscillation.normalized, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, hv]
  exact congrArg (fun a : ℝ => (volume.real (ball (0 : Space ι) R))⁻¹ • a)
    (hi (fun y => |f y|))

private theorem liouville_chart [DecidableEq ι] (hk : 2 ≤ k) (hkn : k ≤ n)
    (hd : N = n)
    {u : FieldOn Ω} (hu : PaperPhi k u) (hz : hessianMeasure k u = 0)
    (hg : Tendsto (fun R : ℝ => Liouville.mean volume
      (fun y => (u (whole n y)).toReal) R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ y, u y = (c : EReal) := by
  subst n
  let e := spaceChart ι
  let b := u ∘ e.symm
  have eq : b ∘ e = u := by funext x; simp only [b,Function.comp_apply,Homeomorph.symm_apply_apply]
  have hb : admissible k b := by
    change Phi k (b ∘ e)
    rw [eq]
    exact (paperPhi_iff (by omega) hkn isOpen_univ).mp hu
  have hbz : spaceMeasure k b = 0 := by
    change (hessianMeasure k (b ∘ e)).map e = 0
    rw [eq,hz,Measure.map_zero]
  let f := fun y => (b y).toReal
  have hf : f ∘ changeBasis ι = fun y => (u (whole N y)).toReal := by
    funext y
    have hy : e (whole N y) = changeBasis ι y := by
      simp only [e,spaceChart,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
      rfl
    exact congrArg EReal.toReal ((congrArg b hy.symm).trans (congrFun eq (whole N y)))
  have hbg : Tendsto (fun R : ℝ => Liouville.mean volume f R / R) atTop (𝓝 0) := by
    refine hg.congr fun R => ?_
    rw [← mean_change_basis f R,hf]
  obtain ⟨c,hc⟩ := Reg.lemma_4_2 hk hkn hb hbz hbg
  exact ⟨c,fun y => (congrFun eq y).symm.trans (hc (e y))⟩

/-- Lemma 4.3. Constancy is pointwise, including at any putative poles. -/
theorem lemma_4_2 (hk : 2 ≤ k) (hkn : k ≤ n)
    {u : FieldOn Ω} (hu : PaperPhi k u) (hz : hessianMeasure k u = 0)
    (hg : Tendsto (fun R : ℝ => Liouville.mean volume
      (fun y => (u (whole n y)).toReal) R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ y, u y = (c : EReal) :=
  liouville_chart (ι := Fin (n-1)) hk hkn (by simp; omega) hu hz hg

end Hessian.Verified
