import Hessian.TW2Density

/-! # Extension from (5.19) to Theorem 1.1

First interleave two sequences to identify their limits. Then approximate one
member of the varying sequence at a time, choosing the diagonal for a fixed
test function. The approximating functions need only be smooth locally.
-/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported
namespace TW2
variable {n k : ℕ} {Ω : Domain n}

/-- The localized conclusion of Theorem 5.1. -/
def SmoothLimit (Ω : Domain n) (hk : 1 ≤ k) :=
  ∀ (u : Potential Ω k) (p : ℕ → Patch Ω k), Approaches p u →
    ∃ μ : Measure Ω, μ.Regular ∧ WeakTo (fun i => (p i).action hk) μ

def Realizes (hk : 1 ≤ k) (u : Potential Ω k) (μ : Measure Ω) :=
  μ.Regular ∧ ∀ p, Approaches p u → WeakTo (fun i => (p i).action hk) μ

def interleave (p q : ℕ → Patch Ω k) (i : ℕ) := if i%2 = 0 then p i else q i

lemma Approaches.interleaved {p q : ℕ → Patch Ω k} {u : Potential Ω k}
    (hp : Approaches p u) (hq : Approaches q u) : Approaches (interleave p q) u := by
  constructor
  · simpa only [interleave, apply_ite Patch.level] using
      (hp.grows.if' (p := fun i => i%2 = 0) hq.grows)
  · intro j
    refine ((hp.l1 j).if' (p := fun i => i%2 = 0) (hq.l1 j)).congr' ?_
    refine Eventually.of_forall fun i => ?_
    dsimp only [interleave]
    split <;> rfl

theorem well_defined (hk : 1 ≤ k) (dense : DenseSmooth Ω k) (S : SmoothLimit Ω hk)
    (u : Potential Ω k) : ∃ μ, Realizes hk u μ := by
  obtain ⟨p,hp⟩ := dense u
  obtain ⟨μ,hμ,hpμ⟩ := S u p hp
  refine ⟨μ,hμ,fun q hq => ?_⟩
  obtain ⟨ν,_,hqν⟩ := S u q hq
  obtain ⟨τ,_,hm⟩ := S u _ (hp.interleaved hq)
  intro φ
  have even : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have odd : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i+1; omega) tendsto_id
  have ep : (∫ x, φ x ∂μ) = ∫ x, φ x ∂τ := by
    apply tendsto_nhds_unique_of_eventuallyEq ((hpμ φ).comp even) ((hm φ).comp even)
    exact Eventually.of_forall fun i => by simp [interleave]
  have eq : (∫ x, φ x ∂ν) = ∫ x, φ x ∂τ := by
    apply tendsto_nhds_unique_of_eventuallyEq ((hqν φ).comp odd) ((hm φ).comp odd)
    exact Eventually.of_forall fun i => by simp [interleave]
  rw [ep, ← eq]
  exact hqν φ

theorem realizes_unique {hk : 1 ≤ k} (dense : DenseSmooth Ω k)
    {u : Potential Ω k} {μ ν : Measure Ω} (hm : Realizes hk u μ) (hn : Realizes hk u ν) : μ = ν := by
  obtain ⟨p,hp⟩ := dense u
  let _ := hm.1
  let _ := hn.1
  exact Measure.ext_of_integral_eq_on_compactlySupported fun φ =>
    tendsto_nhds_unique (hm.2 p hp φ) (hn.2 p hp φ)

theorem smooth_agreement {hk : 1 ≤ k} {u : Potential Ω k} {μ : Measure Ω}
    (h : Realizes hk u μ) (hs : SmoothK k Ω u.real) (φ : C_c(Ω, ℝ)) :
    (∫ x, φ x ∂μ) = testIntegral Ω k u.real φ := by
  have hp : Approaches (fun i => globalPatch Ω i hs) u := by
    refine ⟨tendsto_id, fun j => ?_⟩
    change Tendsto (fun _ : ℕ => gap Ω j u.real u.real) atTop (𝓝 0)
    simp [gap]
  apply tendsto_nhds_unique_of_eventuallyEq (h.2 _ hp φ) tendsto_const_nhds
  exact globalPatch_test hk (fun _ => u.real) (fun _ => hs) φ

private lemma diagonal {u : Potential Ω k} {v : ℕ → Potential Ω k}
    (hv : LocalL1 Ω (fun i => (v i).real) u.real) {p : ℕ → Patch Ω k}
    (hl : ∀ i, i ≤ (p i).level)
    (hg : ∀ i, gap Ω i (p i).f (v i).real < tolerance i) : Approaches p u := by
  refine ⟨tendsto_atTop_mono hl tendsto_id, fun j => ?_⟩
  have ht := tolerance_lim.add (hv j)
  rw [add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => gap_nonneg _ _ _ _) _ ht
  filter_upwards [eventually_ge_atTop j] with i hij
  have hgi := (gap_mono (p i) (v i) hij (hl i)).trans (hg i).le
  exact (gap_tri (Ω := Ω) ((p i).int (hij.trans (hl i))) ((v i).int j) (u.int j)).trans
    (add_le_add_left hgi _)

theorem weak_continuity {hk : 1 ≤ k} (dense : DenseSmooth Ω k)
    {μ : Potential Ω k → Measure Ω} (H : ∀ u, Realizes hk u (μ u))
    {u : Potential Ω k} {v : ℕ → Potential Ω k}
    (hv : LocalL1 Ω (fun i => (v i).real) u.real) (φ : C_c(Ω, ℝ)) :
    Tendsto (fun i => ∫ x, φ x ∂μ (v i)) atTop (𝓝 (∫ x, φ x ∂μ u)) := by
  have choose_one (i : ℕ) : ∃ p : Patch Ω k, i ≤ p.level ∧
      gap Ω i p.f (v i).real < tolerance i ∧
      dist (p.action hk φ) (∫ x, φ x ∂μ (v i)) < tolerance i := by
    obtain ⟨q,hq⟩ := dense (v i)
    have ht := (H (v i)).2 q hq φ
    obtain ⟨j,hj,hj',hj''⟩ := ((hq.grows.eventually (eventually_ge_atTop i)).and
      (((hq.l1 i).eventually (gt_mem_nhds (tolerance_pos i))).and
        (Metric.tendsto_nhds.mp ht _ (tolerance_pos i)))).exists
    exact ⟨q j,hj,hj',hj''⟩
  choose p hl hg he using choose_one
  have hlim := (H u).2 p (diagonal hv hl hg) φ
  rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
  have ht := tolerance_lim.add hlim
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun i => ?_) ht
  exact (dist_triangle _ ((p i).action hk φ) _).trans
    (add_le_add_left ((dist_comm _ _).trans_le (he i).le) _)

/-- The classical potential-theoretic convergence input quoted on page 581. -/
def MeasureToL1 (Ω : Domain n) (k : ℕ) :=
  ∀ (v : ℕ → Potential Ω k) (u : Potential Ω k), InMeasure v u →
    LocalL1 Ω (fun i => (v i).real) u.real

def Conclusion (Ω : Domain n) (k : ℕ) :=
  ∃ μ : Potential Ω k → Measure Ω, (∀ u, (μ u).Regular) ∧
    (∀ u, SmoothK k Ω u.real → ∀ φ : C_c(Ω, ℝ),
      (∫ x, φ x ∂μ u) = testIntegral Ω k u.real φ) ∧
    (∀ v u, InMeasure v u → ∀ φ : C_c(Ω, ℝ),
      Tendsto (fun i => ∫ x, φ x ∂μ (v i)) atTop (𝓝 (∫ x, φ x ∂μ u)))

theorem theorem1_1 (hk : 1 ≤ k) (dense : DenseSmooth Ω k) (S : SmoothLimit Ω hk)
    (L : MeasureToL1 Ω k) : Conclusion Ω k := by
  choose μ H using well_defined hk dense S
  exact ⟨μ,fun u => (H u).1, fun u => smooth_agreement (H u),
    fun v u hv => weak_continuity dense H (L v u hv)⟩

end TW2
