import Hessian.Window
import Hessian.WindowRelaxed

/-! Local submean estimates for functions given on expanding balls. On
each fixed ball a smooth cutoff is identically one on a smaller ball,
so the global submean calculation applies there. -/
open MeasureTheory Filter Topology Set Metric
noncomputable section
namespace Hessian.Reg
open Conditional ClassicalBounds

private theorem local_submean {n k : ℕ} {u : TW2.Space n → ℝ} {x : TW2.Space n}
    {r R : ℝ} (hk : 1 ≤ k) (hu : TW2.SmoothK k (ball x R) u)
    (hr : 0 < r) (hrR : r < R) :
    volume.real (ball x r) * u x ≤ ∫ z in ball x r, u z := by
  have hV : TW2.Interior (ball x r) (ball x R) :=
    ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR)⟩
  obtain ⟨W, φ, _, hW, hφ, hs, _, hone, _⟩ := TW2.cutoff_exists isOpen_ball hV
  let g := fun z => φ z * u z
  have hgs : tsupport g ⊆ W := tsupport_mul_subset_left.trans hs
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball x R
    · exact hφ.contDiffAt.mul (hu.1.contDiffAt (isOpen_ball.mem_nhds hz))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hW.sub (hgs h)))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have he (y) (hy : y ∈ ball x r) : g y = u y := by simp [g, hone _ hy]
  have hf (y) (hy : y ∈ ball x r) : 0 ≤ TW2.F 1 g y := by
    have h : g =ᶠ[𝓝 y] u := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact he z hz
    unfold TW2.F TW2.hess
    rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact (hu.2 y (hV.sub hy)).2 1 le_rfl hk
  have hmean := TW2.average_lower x hr hg hf
  rwa [he x (mem_ball_self hr), setIntegral_congr_fun measurableSet_ball he] at hmean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem window_submean {p : Y → ℝ} {x : Y} {r R : ℝ} (hk : 1 ≤ k)
    (hw : window k x R p) (hr : 0 < r) (hrR : r < R) :
    volume.real (ball x r) * p x ≤ ∫ z in ball x r, p z := by
  let e := changeBasis ι
  have h := e.measurePreserving.restrict_preimage
    (show MeasurableSet (ball x r) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball] at h
  have hi := h.integral_comp (G := ℝ) e.toHomeomorph.measurableEmbedding
  have hv : volume.real (ball (e.symm x) r) = volume.real (ball x r) := by
    simpa only [setIntegral_one_eq_measureReal] using hi (fun _ => (1 : ℝ))
  have hmem (z) (hz : z ∈ ball (e.symm x) R) : e z ∈ ball x R := by
    change z ∈ e ⁻¹' ball x R
    rwa [LinearIsometryEquiv.preimage_ball]
  have hs : TW2.SmoothK k (ball (e.symm x) R) (p ∘ e) := by
    constructor
    · exact fun z hz => ((hw _ (hmem _ hz)).1.comp z e.contDiff.contDiffAt).contDiffWithinAt
    · intro z hz
      rw [show e = changeBasis ι from rfl,changeBasis_H,TW2Bridge.cone_iff]
      exact (hw _ (hmem _ hz)).2
  have hm := local_submean hk hs hr hrR
  simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, hv, hi p] using hm

variable {p : ℕ → Space ι → ℝ} {f : Space ι → ℝ}

/-- A local L¹ convergent subsequence on each ball yields the lower
inequality for the upper relaxed limit. -/
theorem window_relaxed_lower
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k (0 : Y) R (p i))
    (hi : LocallyIntegrable f volume)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ y in ball 0 R, |p i y - f y|) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, (f x : EReal) ≤ relaxed p x := by
  have hall : ∀ᵐ x ∂volume, ∀ l : ℕ, x ∈ ball (0 : Y) (2^l) → (f x : EReal) ≤ relaxed p x := by
    rw [ae_all_iff]
    intro l
    apply (ae_restrict_iff' measurableSet_ball).mp
    let R : ℝ := 2^l
    have hR : 0 < R := by unfold R; positivity
    have had : ∀ᶠ i in atTop, IntegrableOn (p i) (ball 0 R) volume :=
      (hp (R+1) (add_pos hR zero_lt_one)).mono fun i hi' =>
        let h : ContinuousOn (p i) (closedBall 0 R) := fun x hx =>
          (hi' x (closedBall_subset_ball (lt_add_one R) hx)).1.continuousAt.continuousWithinAt
        (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    obtain ⟨m,hm⟩ := eventually_atTop.mp had
    have ht := tendsto_add_atTop_nat m
    obtain ⟨φ,hφ,hx⟩ := Liouville.subsequence (P := volume.restrict (ball (0:Y) R))
      (f := fun i => p (i+m))
      ((hi.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      (fun i => hm _ (Nat.le_add_left _ _)) ((hl R hR).comp ht)
    filter_upwards [hx] with x hx'
    exact subseq_le_relaxed (p := p) (x := x) (ht.comp hφ.tendsto_atTop) hx'
  filter_upwards [hall] with x hx
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (dist x 0) (by norm_num : (1 : ℝ) < 2)
  exact hx l (mem_ball.mpr hl)

end Hessian.Reg
