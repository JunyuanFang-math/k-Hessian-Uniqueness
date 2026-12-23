import Hessian.EstTest
import Hessian.EstBoostLimit

/-! Weighted gradient and local mass estimates. The flux for the last
mass inequality corresponds to p = 0 and needs no spectral gap at order k. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}
open Hessian.MatrixPart
variable {j : ℕ} {v : FieldFn n}

lemma last_lower (hU : IsOpen U) (hu : SmoothK k U u) (he : 0 < ε)
    (j : ℕ) {x} (hx : x ∈ U) :
    (((j:ℝ)+1) * (1 - 0 * cost n k j)) * (gp ε 0 u x * F (j+1) u x) ≤
      pairD j u (gradField (gp ε 0 u) u) x := by
  rw [pair_gradField hU hu.1 (gp_cd hU hu.1 he 0) j hx]
  simp only [dir_power hU hu.1 hx he, zero_mul, zero_div, Finset.sum_const_zero, add_zero,
    sub_zero, mul_one, mul_zero]
  exact le_of_eq (mul_left_comm _ _ _)

lemma cutoff_weighted (hkn : k ≤ n) (hj : j < k) (hp : 0 ≤ p)
    (hr : p = 0 ∨ j+1 < k ∧ GradRange n k (j+1) p)
    (U V : Set (Space n)) (hU : IsOpen U) (hV : Interior V U) :
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      gradMass (j+1) p V u ≤ D * gradMass j (p+1) W u := by
  obtain ⟨W,φ,D,hW,hc,hs,hf,hφ,hD,hd⟩ := cutoff_exists hU hV
  let c := ((j:ℝ)+1) * (1 - p * cost n k j)
  have hcp : 0 < c := by
    apply mul_pos (by positivity)
    rcases hr with rfl|⟨h,r⟩
    · simp
    · exact cost_strict hkn h r
  have hVW : V ⊆ W := fun x hx =>
    hs (subset_tsupport φ (show φ x ≠ 0 by rw [hφ x hx]; norm_num))
  refine ⟨W, (n:ℝ)^3 * D / c,hW,by positivity,?_⟩
  intro u hu
  refine le_of_tendsto_of_tendsto (gp_limit hU hV hu.smooth.1 hp (j+1))
    ((gp_limit hU hW hu.smooth.1 (show 0 ≤ p+1 by positivity) j).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  let d := fun x => c * (gp ε p u x * F (j+1) u x)
  have hl (x) (hx : x ∈ U) : d x ≤ pairD j u (gradField (gp ε p u) u) x := by
    rcases hr with rfl|⟨h,_⟩
    · exact last_lower hU hu.smooth hε j hx
    · exact weighted_lower hkn h hU hu.smooth hε hp hx
  have hdl : ContinuousOn d U := continuousOn_const.mul
    ((gp_cd hU hu.smooth.1 hε p).continuousOn.mul (continuous_F hU hu.smooth.1 _))
  have hi (x) (_ : x ∈ U) (i) : |gradField (gp ε p u) u i x| ≤ gp ε (p+1) u x := by
    rw [gp_add hε, gradField, abs_mul, abs_of_pos (gp_pos hε _ _ _)]
    exact mul_le_mul_of_nonneg_left (dir_gp hε u x i) (gp_pos hε _ _ _).le
  have hb := newton_test hkn hj hU hW hu.smooth hc hs (fun x => (hf x).1) hd _
    (gradField_cd hU hu.smooth.1 (gp_cd hU hu.smooth.1 hε _)) hdl
    (gp_cd hU hu.smooth.1 hε _).continuousOn hl hi
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp, mul_comm _ c, ← integral_const_mul]
  apply le_trans _ hb
  have hpos (x) (hx : x ∈ W) : 0 ≤ φ x * d x :=
    mul_nonneg (hf x).1 (mul_nonneg hcp.le (mul_nonneg (gp_pos hε _ _ _).le
      (F_nonneg_smooth hu.smooth (hW.sub hx) hj)))
  calc
    _ = ∫ x in V, φ x * d x := setIntegral_congr_fun hV.isOpen.measurableSet fun x hx =>
      by rw [hφ x hx,one_mul]
    _ ≤ _ := setIntegral_mono_set (hW.int (hc.continuous.continuousOn.mul hdl))
      ((ae_restrict_mem hW.isOpen.measurableSet).mono hpos) (Eventually.of_forall fun _ hx => hVW hx)

theorem gradient_inputs (hk : 2 ≤ k) (hkn : k ≤ n) : GradientInputs n k where
  seed := grad_seed hk hkn
  sobolev _ _ := powered_sobolev hk hkn
  cutoff _ hj _ hr := cutoff_weighted hkn (by omega) hr.1 (.inr ⟨hj,hr⟩)

/-- The local weighted gradient bounds in Theorem 4.1 of Hessian measures II. -/
theorem gradient_bound (hk : 2 ≤ k) (hkn : k ≤ n) (hj : j < k) (hr : GradRange n k j p) :
    GradBound n k j p :=
  theorem4_1 (by omega) hkn (gradient_inputs hk hkn) hj hr


/-- The top mass follows by testing the Newton tensor against the gradient.
This proof avoids the replacement hypothesis in the imported reduction. -/
theorem mass_bound (hk : 1 ≤ k) (hkn : k ≤ n) : MassBound n k := by
  by_cases hk1 : k = 1
  · subst k
    exact theorem3_1_linear n
  have hk2 : 2 ≤ k := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr : GradRange n (j+1) j 1 := by
    refine ⟨zero_le_one, ?_⟩
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  intro U V hU hV
  obtain ⟨W,D,hW,hD,ht⟩ := cutoff_weighted hkn (Nat.lt_succ_self j) le_rfl
    (.inl rfl) U V hU hV
  obtain ⟨B,hB,hg⟩ := gradient_bound hk2 hkn (Nat.lt_succ_self j) hr U W hU hW
  refine ⟨D*B,mul_nonneg hD hB,fun u hu => ?_⟩
  have h := ht u hu
  rw [zero_add] at h
  have heq : (j:ℝ) + 1 = ↑(j+1:ℕ) := by push_cast; rfl
  have hg' := hg u hu
  rw [heq,Real.rpow_natCast] at hg'
  rw [mul_assoc]
  simpa only [gradMass, Real.rpow_zero, one_mul, mass] using
    h.trans (mul_le_mul_of_nonneg_left hg' hD)

theorem mass_two (hn : 2 ≤ n) : MassBound n 2 :=
  mass_bound (by decide) hn

end TW2
