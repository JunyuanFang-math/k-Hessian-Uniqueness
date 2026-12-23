import Hessian.TW2Extension
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Theorem 5.1 for k=1, without any nonlinear analytic hypotheses -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
namespace TW2
variable {n : ℕ} {Ω : Domain n} {K : Set (Space n)} {u : Potential Ω 1}
  {p : ℕ → Patch Ω 1}

lemma covered (hK : IsCompact K) (hs : K ⊆ Ω) : ∃ j, K ⊆ region Ω j := by
  have he : (Subtype.val : Ω → Space n) '' (Subtype.val ⁻¹' K) = K :=
    image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hs)
  have hc : IsCompact ((Subtype.val : Ω → Space n) ⁻¹' K) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by rwa [he])
  obtain ⟨j,hj⟩ := (exhaustion Ω).exists_superset_of_isCompact hc
  exact ⟨j,he.ge.trans (image_mono hj)⟩

lemma restrict_test {g : FieldFn n} (hg : Continuous g) (hK : IsCompact K)
    (hs : K ⊆ Ω) (ht : tsupport g ⊆ K) :
    ∃ ψ : C_c(Ω, ℝ), ∀ x : Ω, ψ x = g x := by
  obtain ⟨j,hj⟩ := covered hK hs
  refine ⟨⟨⟨fun x => g x, hg.comp continuous_subtype_val⟩,
    HasCompactSupport.of_support_subset_isCompact ((exhaustion Ω).isCompact j) ?_⟩, fun _ => rfl⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hj (ht (subset_tsupport g (show (x : Space n) ∈ Function.support g from hx)))
  exact (Subtype.ext he : y = x) ▸ hy

lemma extend_test (φ : C_c(Ω, ℝ)) :
    ∃ g : FieldFn n, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      ∀ x : Ω, φ x = g x := by
  classical
  let g : FieldFn n := fun x => if hx : x ∈ Ω then φ ⟨x,hx⟩ else 0
  have he (x : Ω) : φ x = g x := by simp [g]
  let L := Subtype.val '' tsupport (⇑φ)
  have hl : IsCompact L := φ.hasCompactSupport.image continuous_subtype_val
  have hs : L ⊆ (Ω : Set (Space n)) := fun _ ⟨y,_,hy⟩ => hy ▸ y.property
  have ht : tsupport g ⊆ L := by
    apply closure_minimal _ hl.isClosed
    intro x hx
    by_cases h : x ∈ Ω
    · exact ⟨⟨x,h⟩,subset_tsupport (⇑φ) (show (⟨x,h⟩ : Ω) ∈ Function.support (⇑φ) by change φ ⟨x,h⟩ ≠ 0; rw [he]; exact hx),rfl⟩
    · exact (hx (by simp [g,h])).elim
  refine ⟨g,?_,hl.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hs,he⟩
  have hgc : ContinuousOn g Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact φ.continuous.congr fun x => he x
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · exact hgc.continuousAt (Ω.isOpen.mem_nhds hx)
  · apply continuousAt_const.congr (f := fun _ => (0:ℝ))
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
    exact (image_eq_zero_of_notMem_tsupport (f := g) (fun h => hy (ht h))).symm

lemma smooth_test_limit (hp : Approaches p u) (φ : C_c(Ω, ℝ)) {g : FieldFn n}
    (hc : ContDiff ℝ 2 g) (hK : IsCompact K) (hs : K ⊆ Ω) (ht : tsupport g ⊆ K)
    (he : ∀ x : Ω, φ x = g x) :
    ∃ c : ℝ, Tendsto (fun m => (p m).action le_rfl φ) atTop (𝓝 c) := by
  obtain ⟨j,hj⟩ := covered hK hs
  let S := region Ω j
  have hS : IsCompact S := region_compact Ω j
  let d := F 1 g
  have hdc : ContinuousOn d S := (continuous_F isOpen_univ hc.contDiffOn 1).mono (subset_univ S)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hdc
  have hi (w : FieldFn n) (hw : IntegrableOn w S volume) :
      IntegrableOn (fun x => d x * w x) S volume :=
    hw.bdd_mul (hdc.aestronglyMeasurable hS.measurableSet)
      ((ae_restrict_mem hS.measurableSet).mono hB)
  have hform (m : ℕ) (hm : j ≤ (p m).level) :
      (p m).action le_rfl φ = ∫ x in S, d x * (p m).f x := by
    have ht' := ht.trans (hj.trans (region_mono Ω hm))
    have hout (x : Space n) (hx : x ∉ K) : g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (ht h)
    change (∫ x : Ω in exhaustion Ω (p m).level, φ x * F 1 (p m).f x ∂dx Ω) = _
    simp_rw [he]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have eq := integral_subtype_comap (μ := volume) Ω.isOpen.measurableSet
        (fun x => g x * F 1 (p m).f x)
      refine eq.trans ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hout x (fun h => hx (hs h)), zero_mul])]
      rw [green (p m).openW hK (hj.trans ((region_mono Ω hm).trans (p m).covers))
        hc ht (p m).smooth.1]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hz : d x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (hj (ht (laplace_support g h))))
        rw [hz,zero_mul]
    · intro x hx
      have hz : g x = 0 := by
        by_contra hn
        obtain ⟨y,hy,ey⟩ := ht' (subset_tsupport g (show (x : Space n) ∈ Function.support g from hn))
        exact hx ((Subtype.ext ey : y = x) ▸ hy)
      rw [hz, zero_mul]
  refine ⟨∫ x in S, d x * u.real x, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have htend : Tendsto (fun m => B * gap Ω j (p m).f u.real) atTop (𝓝 0) := by
    simpa using (hp.l1 j).const_mul B
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ htend
  filter_upwards [hp.grows.eventually (eventually_ge_atTop j)] with m hm
  have hm' := hi _ ((p m).int hm)
  have hu' := hi _ (u.int j)
  rw [Real.dist_eq, hform m hm, ← integral_sub hm' hu', gap, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_on (hm'.sub hu').abs ((((p m).int hm).sub (u.int j)).abs.const_mul B)
    hS.measurableSet
  intro x hx
  simp only [Pi.sub_apply, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (hB x hx)) (abs_nonneg _)


private lemma action_control (A : Action Ω) {φ ψ χ : C_c(Ω, ℝ)} {δ : ℝ}
    (h : ∀ x, |φ x - ψ x| ≤ δ * χ x) :
    dist (A φ) (A ψ) ≤ δ * A χ := by
  have h₁ : 0 ≤ δ • χ - (φ-ψ) := fun x =>
    sub_nonneg.mpr ((le_abs_self _).trans (h x))
  have h₂ : 0 ≤ δ • χ - (ψ-φ) := fun x => sub_nonneg.mpr
    ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h x)))
  have a := A.map_nonneg h₁
  have b := A.map_nonneg h₂
  simp only [map_sub, map_smul, smul_eq_mul] at a b
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

lemma linear_test_cauchy (hp : Approaches p u) (φ : C_c(Ω, ℝ)) :
    CauchySeq (fun m => (p m).action le_rfl φ) := by
  obtain ⟨g,hg,hK,hs,he⟩ := extend_test φ
  obtain ⟨V,hV,hsub⟩ := inside_window Ω.isOpen hK hs
  obtain ⟨b,hb,hpos,hbs,hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV.isOpen (isClosed_tsupport _) hsub
  have ht : tsupport b ⊆ closure V := closure_mono hbs.subset
  obtain ⟨χ,hχ⟩ := restrict_test hb.continuous hV.compact hV.inside ht
  obtain ⟨c,hc⟩ := smooth_test_limit hp χ (hb.of_le (by simp)) hV.compact hV.inside ht hχ
  have hbound := hc.eventually (gt_mem_nhds (show c < |c|+1 by linarith [le_abs_self c]))
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (show (0:ℝ) < ε/3 by linarith) (|c|+1)
  obtain ⟨f,hf,hfg,hfs⟩ := hg.exists_contDiff_approx ⊤ (continuous_const (y := δ)) (fun _ => hδ)
  have hft : tsupport f ⊆ tsupport g := closure_mono hfs
  obtain ⟨ψ,hψ⟩ := restrict_test hf.continuous hK hs hft
  obtain ⟨d,hd⟩ := smooth_test_limit hp ψ (hf.of_le (by simp)) hK hs hft hψ
  have he' (x : Ω) : |φ x - ψ x| ≤ δ * χ x := by
    rw [he,hψ,hχ]
    by_cases hx : (x : Space n) ∈ tsupport g
    · rw [(hb1 x).mp hx,mul_one,abs_sub_comm,← Real.dist_eq]
      exact (hfg x).le
    · rw [image_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport (f := f) (fun h => hx (hft h)),sub_zero,abs_zero]
      exact mul_nonneg hδ.le (hpos (mem_range_self _)).1
  have hap : ∀ᶠ m in atTop, dist ((p m).action le_rfl φ) ((p m).action le_rfl ψ) < ε/3 := by
    filter_upwards [hbound] with m hm
    refine (action_control _ he').trans_lt ?_
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right hm hδ).trans hsmall
  obtain ⟨N,hN⟩ := eventually_atTop.mp hap
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq (ε/3) (by linarith)
  refine ⟨max N M, fun i hi j hj => ?_⟩
  have hi' := hN i ((le_max_left _ _).trans hi)
  have hj' := hN j ((le_max_left _ _).trans hj)
  have hij := hM i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  refine (dist_triangle4_right _ _ ((p i).action le_rfl ψ) ((p j).action le_rfl ψ)).trans_lt ?_
  linarith

/-- Full localized Theorem 5.1 in the linear case. -/
theorem linear_smooth_limit (Ω : Domain n) : SmoothLimit Ω (le_rfl : 1 ≤ 1) :=
  fun _ _ hp => weak_of_cauchy _ (linear_test_cauchy hp)

theorem theorem5_1_linear (v : ℕ → FieldFn n) (hv : ∀ i, SmoothK 1 Ω (v i))
    (h : LocalL1 Ω v u.real) :
    ∃ μ : Measure Ω, μ.Regular ∧ ∀ φ : C_c(Ω, ℝ),
      Tendsto (fun i => testIntegral Ω 1 (v i) φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have hp : Approaches (fun i => globalPatch Ω i (hv i)) u := ⟨tendsto_id, h⟩
  obtain ⟨μ,hμ,hw⟩ := linear_smooth_limit Ω u _ hp
  exact ⟨μ,hμ,fun φ => (hw φ).congr' (globalPatch_test le_rfl v hv φ)⟩

theorem theorem1_1_linear (D : DenseSmooth Ω 1) (L : MeasureToL1 Ω 1) :
    Conclusion Ω 1 := theorem1_1 le_rfl D (linear_smooth_limit Ω) L

/-- For k=1 the required diagonal in Theorem 4.3 is just restriction of L¹. -/
theorem theorem4_3_linear (n : ℕ) : EnergyBound n 1 0 1 := by
  intro U V _ hV
  refine ⟨1,zero_le_one,fun v hv => ?_⟩
  simp only [one_mul,pow_one,energy,F,minors,mul_one,size]
  exact setIntegral_mono_set hv.finite.abs (Eventually.of_forall fun x => abs_nonneg _)
    (Eventually.of_forall fun _ hx => hV.sub hx)

/-- At q=0, Theorem 4.1 coincides with the mass bound of order l. -/
theorem gradient_zero {k l : ℕ} (hl : l ≤ k) (B : MassBound n l) : GradBound n k l 0 := by
  intro U V hU hV
  obtain ⟨C,hC,h⟩ := B U V hU hV
  refine ⟨C,hC,fun v hv => ?_⟩
  have hi : Input l U v :=
    ⟨⟨hv.smooth.1,fun x hx => ⟨(hv.smooth.2 x hx).1,
      fun j hj hle => (hv.smooth.2 x hx).2 j hj (hle.trans hl)⟩⟩, hv.nonpos,hv.finite⟩
  simpa only [gradMass,mass,Real.rpow_zero,one_mul,add_zero,Real.rpow_natCast] using h v hi

theorem theorem4_1_zero_zero (n k : ℕ) : GradBound n k 0 0 :=
  gradient_zero (Nat.zero_le _) mass_zero

theorem theorem4_1_one_zero {k : ℕ} (hk : 1 < k) (n : ℕ) : GradBound n k 1 0 :=
  gradient_zero hk.le (theorem3_1_linear n)

end TW2
