import Hessian.TW2Continuity
import Hessian.TW2SectionTwo

/-! # Passage from decreasing approximation to L¹ on an exhaustion -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace TW2
variable {n k : ℕ} {Ω : Domain n}

/-- Smooth converse to the mean criterion, as used after (1.4). -/
def SmoothCriterion (n k : ℕ) :=
  ∀ (U : Set (Space n)) (v : FieldFn n), IsOpen U → ContDiffOn ℝ 2 v U →
    KConvex k U (fun x => ↑(v x)) → SmoothK k U v

def DenseSmooth (Ω : Domain n) (k : ℕ) :=
  ∀ u : Potential Ω k, ∃ p : ℕ → Patch Ω k, Approaches p u

def tolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma tolerance_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity
lemma tolerance_lim : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma gap_mono (p : Patch Ω k) (u : Potential Ω k) {i j : ℕ} (h : i ≤ j)
    (hj : j ≤ p.level) : gap Ω i p.f u.real ≤ gap Ω j p.f u.real :=
  setIntegral_mono_set ((p.int hj).sub (u.int j)).abs
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h' => region_mono Ω h h')

lemma approximation_l1 (u : Potential Ω k) (j : ℕ) {V : Set (Space n)}
    (hs : region Ω j ⊆ V) {v : ℕ → FieldFn n} (hc : ∀ i, ContinuousOn (v i) V)
    (hd : ∀ x ∈ V, Antitone fun i => v i x)
    (hl : ∀ x ∈ V, Tendsto (fun i => (v i x : EReal)) atTop (𝓝 (u.val x))) :
    Tendsto (fun i => gap Ω j (v i) u.real) atTop (𝓝 0) := by
  let ν := volume.restrict (region Ω j)
  have hν : ∀ᵐ x ∂ν, x ∈ region Ω j := ae_restrict_mem (region_compact Ω j).measurableSet
  have hi (i) : Integrable (v i) ν :=
    ((hc i).mono hs).integrableOn_compact (region_compact Ω j)
  have hf (i) : Integrable (fun x => |v i x - u.real x|) ν := ((hi i).sub (u.int j)).abs
  have ht : ∀ᵐ x ∂ν, Tendsto (fun i => v i x) atTop (𝓝 (u.real x)) := by
    filter_upwards [hν, ae_restrict_of_ae u.proper] with x hx hp
    have hxΩ := region_inside Ω j hx
    simpa [Function.comp_def, Potential.real] using
      (EReal.tendsto_toReal (u.adm.finiteAbove x hxΩ) (hp hxΩ)).comp (hl x (hs hx))
  have hdom (i) : ∀ᵐ x ∂ν, ‖|v i x - u.real x|‖ ≤ |v 0 x - u.real x| := by
    filter_upwards [hν, ht] with x hx htx
    have hlo : u.real x ≤ v i x :=
      le_of_tendsto htx ((eventually_ge_atTop i).mono fun _ h => hd x (hs hx) h)
    have hhi : v i x ≤ v 0 x := hd x (hs hx) (Nat.zero_le i)
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact (sub_le_sub_right hhi (u.real x)).trans (le_abs_self _)
  have hend : ∀ᵐ x ∂ν, Tendsto (fun i => |v i x - u.real x|) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
    filter_upwards [ht] with x hx
    simpa using (hx.sub_const (u.real x)).abs
  have h := tendsto_integral_of_dominated_convergence _ (fun i => (hf i).aestronglyMeasurable)
    (hf 0) hdom hend
  rw [integral_zero] at h
  exact h

lemma local_density (crit : SmoothCriterion n k)
    (approx : ∀ u : Potential Ω k, ∀ V, Interior V Ω → Approx (Tests n k) V u.val) :
    DenseSmooth Ω k := by
  intro u
  have hex (j : ℕ) : ∃ p : Patch Ω k, p.level = j ∧ gap Ω j p.f u.real < tolerance j := by
    obtain ⟨V,hV,hs⟩ := inside_window Ω.isOpen (region_compact Ω j) (region_inside Ω j)
    obtain ⟨v,hv,hd,hl⟩ := approx u V hV
    have h := approximation_l1 u j hs (fun i => (hv i).1.continuousOn) hd hl
    obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds (tolerance_pos j))).exists
    exact ⟨⟨j, v i, V, hV.isOpen, hs, hV.sub, crit V (v i) hV.isOpen (hv i).1 (hv i).2⟩, rfl, hi⟩
  choose p hp he using hex
  refine ⟨p, ⟨tendsto_atTop_mono (fun i => (hp i).ge) tendsto_id,
    fun j => squeeze_zero' (Eventually.of_forall fun _ => gap_nonneg _ _ _ _) ?_ tolerance_lim⟩⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  exact (gap_mono (p i) u hi (hp i).ge).trans (he i).le

end TW2
