import Hessian.EstTW3Upper
import Hessian.ApproxDecreasing
import Mathlib.Topology.UniformSpace.Dini

/-! Smooth majorants for finite continuous approximants.
The error is prescribed on a compact set. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {a b : ℕ → FieldOn D} {f g : FieldOn D}

lemma finite_cont (hg : Phi k g) (hc : Continuous g) (hf : ∀ x, g x ≠ ⊥) :
    Continuous (fun x => (g x).toReal) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (EReal.tendsto_toReal (hg.noTop x) (hf x)).comp (hc.tendsto x)

lemma uniform_above (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D) (hg : Phi k g)
    (hc : Continuous g) (hf : ∀ x, g x ≠ ⊥) {K : Set D} (hK : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v : Point n → ℝ, ContDiff ℝ 2 v ∧ ∀ x ∈ K,
      closedCone k (hessian v x.val) ∧ (g x).toReal ≤ v x.val ∧ v x.val ≤ (g x).toReal + ε := by
  obtain ⟨w,hw,ha,hm,hl⟩ := TW2.decreasing_approximation hk hkn hD hg K hK
  have hh (x) (hx : x ∈ K) : Tendsto (fun i => w i x.val) atTop (𝓝 (g x).toReal) := by
    simpa only [Function.comp_def,EReal.toReal_coe] using
      (EReal.tendsto_toReal (hg.noTop x) (hf x)).comp (hl x hx)
  have hu := Antitone.tendstoUniformlyOn_of_forall_tendsto
    (F := fun i (x : D) => w i x.val) hK
    (fun i => ((hw i).continuous.comp continuous_subtype_val).continuousOn) hm
    (finite_cont hg hc hf).continuousOn hh
  obtain ⟨i,hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) ε he).exists
  refine ⟨w i,(hw i).of_le (by simp),fun x hx => ⟨ha i x hx,?_,?_⟩⟩
  · exact le_of_tendsto (hh x hx) ((eventually_ge_atTop i).mono fun _ h => hm x hx h)
  · have h := hi x hx
    rw [Real.dist_eq,abs_lt] at h
    linarith

def tol (i : ℕ) := 1 / ((i:ℝ)+1)
lemma tol_pos (i : ℕ) : 0 < tol i := by unfold tol; positivity
lemma tol_anti : StrictAnti tol := by
  intro i j hij
  unfold tol
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
lemma tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma close_approx (hD : IsOpen D) (hl : LocalL1 (dx D) b g)
    {w : ℕ → Point n → ℝ} (hw : ∀ i, ContDiff ℝ 2 (w i))
    (he : ∀ K : Set D, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K,
      closedCone k (hessian (w i) x.val) ∧ (b i x).toReal ≤ w i x.val ∧
        w i x.val ≤ (b i x).toReal + tol i) : Approximates k g w := by
  let _ := finite_dx hD
  refine ⟨?_,fun K hK => (he K hK).mono fun i hi x hx => ⟨(hw _).contDiffAt,(hi x hx).1⟩⟩
  intro K hK
  have ht := (ENNReal.Tendsto.mul_const (b := dx D K) (ENNReal.tendsto_ofReal tol_zero)
    (.inr hK.measure_lt_top.ne)).add (hl K hK)
  rw [ENNReal.ofReal_zero,zero_mul,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [he K hK] with i hi
  rw [← setLIntegral_const,← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [EReal.toReal_coe,← ENNReal.ofReal_add (tol_pos _).le (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ (b i x).toReal _).trans (add_le_add ?_ le_rfl)
  rw [abs_of_nonneg (sub_nonneg.mpr (hi x hx).2.1)]
  linarith [(hi x hx).2.2]

end Hessian.Locality
