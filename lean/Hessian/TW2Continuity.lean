import Hessian.TW2Patches

/-! # Theorem 5.1. From local weighted differences to weak convergence -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {u : Potential Ω k} {p : ℕ → Patch Ω k}

/-- (5.2) and the weighted difference in (5.4), of order i. -/
def weightedGap (p : ℕ → Patch Ω k) (j i : ℕ) (z : PairIndex) :=
  let v := (p z.1).f
  let w := (p z.2).f
  ∫ t in Icc (0:ℝ) 1, ∫ x in region Ω j,
    F i (fun y => t * v y + (1-t) * w y) x * |v x - w x|

lemma weightedGap_zero (p : ℕ → Patch Ω k) (j : ℕ) (z : PairIndex) :
    weightedGap p j 0 z = gap Ω j (p z.1).f (p z.2).f := by
  simp [weightedGap, F, minors, gap, Real.volume_real_Icc]

lemma Approaches.base (h : Approaches p u) (j : ℕ) :
    Tendsto (weightedGap p j 0) atTop (𝓝 0) := by
  have hf : Tendsto (Prod.fst : PairIndex → ℕ) atTop atTop :=
    by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hs : Tendsto (Prod.snd : PairIndex → ℕ) atTop atTop :=
    by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have ht := ((h.l1 j).comp hf).add ((h.l1 j).comp hs)
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun z => by
    rw [weightedGap_zero]; exact gap_nonneg _ _ _ _) ?_ ht
  filter_upwards [(h.grows.comp hf).eventually (eventually_ge_atTop j),
    (h.grows.comp hs).eventually (eventually_ge_atTop j)] with z hz hz'
  rw [weightedGap_zero]
  have hh := gap_tri (Ω := Ω) ((p z.1).int hz) (u.int j) ((p z.2).int hz')
  have he : gap Ω j u.real (p z.2).f = gap Ω j (p z.2).f u.real := by
    unfold gap
    exact integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)
  rw [he] at hh
  exact hh

/-- Outstanding local PDE estimates. The indices J select the nested
integration regions for each test. The last line includes the approximation
error incurred by replacing a continuous test by smooth tests. -/
def LocalEstimates (hk : 1 ≤ k) (p : ℕ → Patch Ω k) :=
  ∀ φ : C_c(Ω, ℝ), ∀ η : ℝ, 0 < η → ∃ (J : ℕ → ℕ) (C : ℝ),
    (∀ i < k-1, Nonempty (ErrorStep (weightedGap p (J i) i)
      (weightedGap p (J (i+1)) (i+1)))) ∧
    ∀ᶠ z : PairIndex in atTop,
      dist ((p z.1).action hk φ) ((p z.2).action hk φ) ≤
        η + C * |weightedGap p (J (k-1)) (k-1) z|

/-- Localized form of 5.1 for use in the diagonal argument. -/
theorem theorem5_1_local (hk : 1 ≤ k) (h : Approaches p u) (E : LocalEstimates hk p) :
    ∃ μ : Measure Ω, μ.Regular ∧ WeakTo (fun i => (p i).action hk) μ := by
  apply weak_of_estimates (d := k-1)
  intro φ η hη
  obtain ⟨J,C,hs,hf⟩ := E φ η hη
  exact ⟨fun i => weightedGap p (J i) i, C, h.base _, hs, hf⟩

def globalPatch (Ω : Domain n) (j : ℕ) {f : FieldFn n} (hf : SmoothK k Ω f) :
    Patch Ω k := ⟨j, f, Ω, Ω.isOpen, region_inside Ω j, Subset.rfl, hf⟩

def testIntegral (Ω : Domain n) (k : ℕ) (v : FieldFn n) (φ : C_c(Ω, ℝ)) :=
  ∫ x : Ω, φ x * F k v x ∂dx Ω

lemma globalPatch_test (hk : 1 ≤ k) (v : ℕ → FieldFn n) (hv : ∀ i, SmoothK k Ω (v i))
    (φ : C_c(Ω, ℝ)) :
    (fun i => (globalPatch Ω i (hv i)).action hk φ) =ᶠ[atTop]
      (fun i => testIntegral Ω k (v i) φ) := by
  obtain ⟨N,hN⟩ := (exhaustion Ω).exists_superset_of_isCompact φ.hasCompactSupport
  filter_upwards [eventually_ge_atTop N] with i hi
  change (∫ x : Ω in exhaustion Ω i, φ x * F k (v i) x ∂dx Ω) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x = 0 := by
    by_contra hn
    exact hx ((exhaustion Ω).subset hi (hN (subset_closure hn)))
  rw [hz, zero_mul]

theorem theorem5_1 (hk : 1 ≤ k) (v : ℕ → FieldFn n) (hv : ∀ i, SmoothK k Ω (v i))
    (h : LocalL1 Ω v u.real)
    (E : LocalEstimates hk (fun i => globalPatch Ω i (hv i))) :
    ∃ μ : Measure Ω, μ.Regular ∧ ∀ φ : C_c(Ω, ℝ),
      Tendsto (fun i => testIntegral Ω k (v i) φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have hp : Approaches (fun i => globalPatch Ω i (hv i)) u := ⟨tendsto_id, h⟩
  obtain ⟨μ,hμ,hw⟩ := theorem5_1_local hk hp E
  exact ⟨μ,hμ,fun φ => (hw φ).congr' (globalPatch_test hk v hv φ)⟩

end TW2
