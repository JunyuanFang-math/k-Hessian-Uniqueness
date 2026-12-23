import Hessian.Tangent
import Hessian.Multipliers
import Hessian.Oscillation

/-! The auxiliary composition in §3. This uses only real representatives
off volume-null sets and includes the origin of the closed negative quadrant. -/
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Hessian.Rescaling
noncomputable section

theorem harmonic_lip {a b c : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) :
    |a*b/(a+b) - c*b/(c+b)| ≤ |a-c| := by
  rcases hb.eq_or_lt with hb | hb
  · simp [hb]
  have h1 : a+b < 0 := by linarith
  have h2 : c+b < 0 := by linarith
  have eq : a*b/(a+b) - c*b/(c+b) = (a-c) * (b^2/((a+b)*(c+b))) := by
    field_simp [h1.ne,h2.ne]
    ring
  rw [eq, abs_mul]
  have hp : 0 < (a+b)*(c+b) := mul_pos_of_neg_of_neg h1 h2
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg b) hp.le), div_le_iff₀ hp]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hc,
    mul_nonneg_of_nonpos_of_nonpos ha hb.le, mul_nonneg_of_nonpos_of_nonpos hc hb.le]

theorem mix_lip {a b c d : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) (hd : d ≤ 0) :
    |(a+b+a*b/(a+b)) - (c+d+c*d/(c+d))| ≤ 2 * (|a-c| + |b-d|) := by
  have h := harmonic_lip hb hc hd
  rw [mul_comm b c, mul_comm d c, add_comm b c, add_comm d c] at h
  have hg := (abs_sub_le (a*b/(a+b)) (c*b/(c+b)) (c*d/(c+d))).trans
    (add_le_add (harmonic_lip ha hb hc) h)
  rw [show (a+b+a*b/(a+b)) - (c+d+c*d/(c+d)) =
    ((a-c)+(b-d))+(a*b/(a+b)-c*d/(c+d)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hg).trans_eq (two_mul _).symm)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}

theorem mix_integrable (hu : Integrable u μ) (hv : Integrable v μ)
    (hs : ∀ᵐ x ∂μ, u x ≤ 0) (ht : ∀ᵐ x ∂μ, v x ≤ 0) : Integrable (mix u v) μ := by
  have a := hu.aestronglyMeasurable
  have b := hv.aestronglyMeasurable
  have hmm : AEStronglyMeasurable (mix u v) μ :=
    (a.add b).add ((hu.aemeasurable.mul hv.aemeasurable).div (hu.aemeasurable.add hv.aemeasurable)).aestronglyMeasurable
  apply Integrable.mono' ((hu.abs.add hv.abs).const_mul 2) hmm
  filter_upwards [hs,ht] with x hx hy
  simpa [mix, Real.norm_eq_abs] using mix_lip hx hy (le_refl 0) (le_refl 0)

variable {vol : ℕ → Measure X} {U W : ℕ → X → ℝ}

theorem LocalL1.nonpos (hu : LocalL1 vol U u) (hs : ∀ j x, U j x ≤ 0) (l : ℕ) :
    ∀ᵐ x ∂vol l, u x ≤ 0 := by
  have h0 : Integrable (fun x => max (u x) 0) (vol l) :=
    (hu.lim l).sup (integrable_zero _ _ _)
  have he : (∫ x, max (u x) 0 ∂vol l) = 0 := by
    refine le_antisymm (ge_of_tendsto (hu.conv l) (Eventually.of_forall fun j => ?_))
      (integral_nonneg fun _ => le_max_right _ _)
    apply integral_mono h0 (((hu.seq l j).sub (hu.lim l)).abs)
    intro x
    change max (u x) 0 ≤ |U j x - u x|
    exact max_le (by linarith [hs j x, neg_le_abs (U j x - u x)]) (abs_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) h0).mp he] with x hx
  exact (le_max_left (u x) 0).trans_eq hx

theorem LocalL1.mixed (hu : LocalL1 vol U u) (hv : LocalL1 vol W v)
    (hs : ∀ j x, U j x ≤ 0) (ht : ∀ j x, W j x ≤ 0) :
    LocalL1 vol (fun j => mix (U j) (W j)) (mix u v) := by
  have h1 := fun l j => mix_integrable (hu.seq l j) (hv.seq l j)
    (Eventually.of_forall (hs j)) (Eventually.of_forall (ht j))
  have h2 := fun l => mix_integrable (hu.lim l) (hv.lim l) (hu.nonpos hs l) (hv.nonpos ht l)
  refine ⟨h1,h2,fun l => ?_⟩
  have h3 := ((hu.conv l).add (hv.conv l)).const_mul 2
  simp only [add_zero, mul_zero] at h3
  refine (tendsto_const_nhds (x := (0:ℝ))).squeeze h3
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro j
  have ha := ((hu.seq l j).sub (hu.lim l)).abs
  have hb := ((hv.seq l j).sub (hv.lim l)).abs
  dsimp only
  erw [← integral_add ha hb, ← integral_const_mul]
  refine integral_mono_ae (((h1 l j).sub (h2 l)).abs) ((ha.add hb).const_mul _) ?_
  filter_upwards [hu.nonpos hs l, hv.nonpos ht l] with x hx hy
  exact mix_lip (hs j x) (ht j x) hx hy

omit [MeasurableSpace X] in
theorem mix_scale (u v : X → ℝ) (x : X) {a : ℝ} (ha : 0 < a) :
    mix u v x / a = u x / a + v x / a +
      (u x / a) * (v x / a) / (u x / a + v x / a) := by
  rw [mix, add_div, add_div, ← add_div, ← add_div, div_mul_div_comm, div_div_div_comm]
  rw [mul_div_cancel_left₀ a ha.ne', add_div]

end
end Hessian.Rescaling
