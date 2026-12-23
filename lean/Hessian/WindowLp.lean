import Hessian.WindowSelect

/-! Completeness on the nested balls in Lemma 4.1. We choose a single
measurable representative of the compatible local limits. -/
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional Zoom

section L1
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem abs_triangle {a b c : X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ x, |a x - c x| ∂μ) ≤ (∫ x, |a x-b x| ∂μ) + ∫ x, |b x-c x| ∂μ := by
  erw [← integral_add (ha.sub hb).abs (hb.sub hc).abs]
  exact integral_mono (ha.sub hc).abs ((ha.sub hb).abs.add (hb.sub hc).abs)
    (fun x => abs_sub_le _ _ _)

private theorem complete_abs {u : ℕ → X → ℝ}
    (hi : ∀ i, Integrable (u i) μ)
    (hc : Tendsto (fun z : ℕ × ℕ => ∫ x, |u z.1 x - u z.2 x| ∂μ) atTop (𝓝 0)) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧
      Tendsto (fun i => ∫ x, |u i x - f x| ∂μ) atTop (𝓝 0) := by
  let a := fun i => (hi i).toL1 (u i)
  have ha : CauchySeq a := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine hc.congr' (Eventually.of_forall fun z => ?_)
    dsimp only
    erw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hi z.1).coeFn_toL1,(hi z.2).coeFn_toL1] with y h₁ h₂
    simp only [Real.dist_eq,a,h₁,h₂]
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete ha
  refine ⟨f,(Lp.stronglyMeasurable f).measurable,L1.integrable_coeFn f,?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hf).congr' (Eventually.of_forall fun i => ?_)
  erw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hi i).coeFn_toL1] with y hy
  simp only [Real.dist_eq,a,hy]

private theorem agree {u : ℕ → X → ℝ} {a b : X → ℝ}
    (hi : ∀ i, Integrable (u i) μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hta : Tendsto (fun i => ∫ x, |u i x - a x| ∂μ) atTop (𝓝 0))
    (htb : Tendsto (fun i => ∫ x, |u i x - b x| ∂μ) atTop (𝓝 0)) : a =ᵐ[μ] b := by
  have h := hta.add htb
  rw [add_zero] at h
  have z : (∫ x, |a x - b x| ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto' h fun i => ?_) (integral_nonneg fun _ => abs_nonneg _)
    simpa only [abs_sub_comm (a _) (u i _)] using abs_triangle ha (hi i) hb
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (ha.sub hb).abs).mp z
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)
end L1

variable {ι : Type*} [Fintype ι]
local notation "Y" => Space ι

theorem complete_local {u : ℕ → Y → ℝ}
    (hi : ∀ l i, Integrable (u i) (balls volume l))
    (hc : ∀ l : ℕ, Tendsto (fun z : ℕ × ℕ =>
      ∫ x in ball (0 : Y) (2^l), |u z.1 x - u z.2 x|) atTop (𝓝 0)) :
    ∃ f : Y → ℝ, Measurable f ∧ Rescaling.LocalL1 (balls volume) u f := by
  classical
  let B := fun l : ℕ => ball (0 : Y) ((2:ℝ)^l)
  have hi' (l i : ℕ) : IntegrableOn (u i) (B l) volume := (dyadic_int l).mp (hi l i)
  choose g hg hgi ht using fun l => complete_abs (hi' l) (hc l)
  have hs {l j : ℕ} (hle : l ≤ j) : B l ⊆ B j :=
    ball_subset_ball (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle)
  have heq (l j : ℕ) (hle : l ≤ j) : g l =ᵐ[volume.restrict (B l)] g j := by
    refine agree (hi' l) (hgi l) (IntegrableOn.mono_set (hgi j) (hs hle)) (ht l) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht j)
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    exact fun i => setIntegral_mono_set ((hi' j i).sub (hgi j)).abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hs hle h)
  have hex (x : Y) : ∃ l, x ∈ B l := pow_unbounded_of_one_lt (dist x 0)
    (by norm_num : (1:ℝ) < 2)
  let f := fun x => g (Nat.find (hex x)) x
  have hmeas : Measurable f :=
    Measurable.find (p := fun l x => x ∈ B l) hg (fun _ => measurableSet_ball) hex
  have hf (l : ℕ) : f =ᵐ[volume.restrict (B l)] g l := by
    have all : ∀ᵐ x ∂volume, ∀ j : ℕ, j ≤ l → x ∈ B j → g j x = g l x := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j ≤ l
      · exact ((ae_restrict_iff' measurableSet_ball).mp (heq j l hj)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hj h).elim
    filter_upwards [ae_restrict_of_ae all,ae_restrict_mem (show MeasurableSet (B l)
      from measurableSet_ball)] with x hx hxl
    exact hx (Nat.find (hex x)) (Nat.find_min' _ hxl) (Nat.find_spec (hex x))
  refine ⟨f,hmeas,hi,fun l => (dyadic_int l).mpr ((hgi l).congr (hf l).symm),?_⟩
  intro l
  have hlim := (ht l).const_mul ((volume (B l))⁻¹).toReal
  rw [mul_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [balls,Oscillation.normalized,integral_smul_measure,smul_eq_mul]
  exact congrArg (_ * ·) (integral_congr_ae ((hf l).symm.mono fun x hx =>
    congrArg (fun t => |u i x - t|) hx))

end Hessian.Reg
