import Hessian.EstMeasure
import Hessian.TW2LinearLimit

/-! The localized smooth limit theorem for the exhausting patches of [46]. -/
open Set Filter MeasureTheory Topology
open scoped CompactlySupported
noncomputable section

namespace TW2
variable {n k : ℕ} {Ω : Domain n} {u : Potential Ω k} {p : ℕ → Patch Ω k}

/-- On each fixed interior window the patches eventually satisfy the hypotheses
of the Euclidean test criterion. -/
theorem Approaches.window (hp : Approaches p u) {U : Set (Space n)} (hU : Interior U Ω) :
    (∀ᶠ i in atTop, SmoothK k U (p i).f ∧ IntegrableOn (p i).f U volume) ∧
    (∃ M : ℝ, ∀ᶠ i in atTop, size U (p i).f ≤ M) ∧
    Tendsto (fun z : ℕ × ℕ => ∫ x in U, |(p z.1).f x - (p z.2).f x|) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := covered hU.compact hU.inside
  have hsub : U ⊆ region Ω j := subset_closure.trans hj
  have hl := hp.grows.eventually (eventually_ge_atTop j)
  have hu := u.int j
  have hd := hp.l1 j
  refine ⟨?_,⟨1 + size (region Ω j) u.real,?_⟩,?_⟩
  · filter_upwards [hl] with i hi
    have hi' := hsub.trans ((region_mono Ω hi).trans (p i).covers)
    exact ⟨⟨(p i).smooth.1.mono hi', fun x hx => (p i).smooth.2 x (hi' hx)⟩,
      ((p i).int hi).mono_set hsub⟩
  · filter_upwards [hl,hd.eventually (gt_mem_nhds zero_lt_one)] with i hi hdi
    have h := (p i).int hi
    refine le_trans (setIntegral_mono_set h.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hsub hx)) ?_
    refine le_trans ?_ (add_le_add hdi.le le_rfl)
    refine le_trans ?_ (integral_add (h.sub hu).abs hu.abs).le
    apply integral_mono h.abs ((h.sub hu).abs.add hu.abs)
    intro x
    simpa using abs_sub_le ((p i).f x) (u.real x) 0
  · have h1 : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have h2 : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have hsum := (hd.comp h1).add (hd.comp h2)
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [h1.eventually hl,h2.eventually hl] with z hz hz'
    have hi := (p z.1).int hz
    have hi' := (p z.2).int hz'
    refine le_trans (setIntegral_mono_set (hi.sub hi').abs
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hsub hx)) ?_
    refine le_trans ?_ (integral_add (hi.sub hu).abs (hi'.sub hu).abs).le
    apply integral_mono (hi.sub hi').abs ((hi.sub hu).abs.add (hi'.sub hu).abs)
    intro x
    change |(p z.1).f x - (p z.2).f x| ≤ |(p z.1).f x - u.real x| + |(p z.2).f x - u.real x|
    rw [abs_sub_comm ((p z.2).f x)]
    exact abs_sub_le _ _ _

/-- The support of the test lies in the window and, eventually, in each patch. -/
theorem Approaches.test_window (hp : Approaches p u) (hk : 1 ≤ k) (φ : C_c(Ω, ℝ))
    {g : FieldFn n} {V : Set (Space n)} (hV : Interior V Ω)
    (ht : tsupport g ⊆ V) (he : ∀ x : Ω, φ x = g x) :
    ∀ᶠ i in atTop, (p i).action hk φ = ∫ x in V, g x * F k (p i).f x := by
  obtain ⟨j,hj⟩ := covered hV.compact hV.inside
  filter_upwards [hp.grows.eventually (eventually_ge_atTop j)] with i hi
  have ht' := ht.trans (subset_closure.trans (hj.trans (region_mono Ω hi)))
  have hout (x : Space n) (hx : x ∉ V) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (ht h)
  change (∫ x : Ω in exhaustion Ω (p i).level, φ x * F k (p i).f x ∂dx Ω) = _
  simp_rw [he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have eq := integral_subtype_comap (μ := volume) Ω.isOpen.measurableSet
      (fun x => g x * F k (p i).f x)
    refine eq.trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hout x (fun h => hx (hV.sub h)), zero_mul])]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hout x hx, zero_mul])).symm
  · intro x hx
    have hz : g x = 0 := by
      by_contra hn
      obtain ⟨y,hy,ey⟩ := ht' (subset_tsupport g (show (x : Space n) ∈ Function.support g from hn))
      exact hx ((Subtype.ext ey : y = x) ▸ hy)
    rw [hz,zero_mul]

theorem patch_test_cauchy (hk : 1 ≤ k) (hkn : k ≤ n) (hp : Approaches p u)
    (φ : C_c(Ω, ℝ)) : CauchySeq (fun i => (p i).action hk φ) := by
  obtain ⟨g,hg,hc,hs,he⟩ := extend_test φ
  obtain ⟨V,hV,ht⟩ := inside_window Ω.isOpen hc hs
  obtain ⟨U,hU,hVU⟩ := inside_window Ω.isOpen hV.compact hV.inside
  have hV' : Interior V U := ⟨hV.isOpen,hV.compact,hVU⟩
  obtain ⟨hi,hb,hd⟩ := hp.window hU
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (Hessian.euclidean_tests hk hkn hU.isOpen hV' (fun i => (p i).f) hi hb hd g hg ht)
  exact (ha.congr' ((hp.test_window hk φ hV ht he).mono fun _ h => h.symm)).cauchySeq

/-- Theorem 5.1 of [46] for every order, with no local estimate hypothesis. -/
theorem patch_smooth_limit (Ω : Domain n) (hk : 1 ≤ k) (hkn : k ≤ n) : SmoothLimit Ω hk :=
  fun _ _ hp => weak_of_cauchy _ (patch_test_cauchy hk hkn hp)

/-- For a smooth sequence on the whole domain the patch actions reduce
to the integrals of the classical densities. -/
theorem theorem5_1_smooth (hk : 1 ≤ k) (hkn : k ≤ n)
    (v : ℕ → FieldFn n) (hv : ∀ i, SmoothK k Ω (v i)) (h : LocalL1 Ω v u.real) :
    ∃ μ : Measure Ω, μ.Regular ∧ ∀ φ : C_c(Ω, ℝ),
      Tendsto (fun i => testIntegral Ω k (v i) φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have hp : Approaches (fun i => globalPatch Ω i (hv i)) u := ⟨tendsto_id, h⟩
  obtain ⟨μ,hμ,hw⟩ := patch_smooth_limit Ω hk hkn u _ hp
  exact ⟨μ,hμ, fun φ => (hw φ).congr' (globalPatch_test hk v hv φ)⟩

end TW2
