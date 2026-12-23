import SectionFive

/-!
Local L¹ compactness on arbitrary open sets. On each compact subset we
move the error in taking radial means to a cutoff. Its Lipschitz constant
and the admissible range of scales may depend on the compact subset.
A single subsequence works on the whole exhaustion.
-/
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Hessian.Verified
open Reg Reg.Window
namespace CompactInterior
variable {n : ℕ} {r t : ℝ}
local notation "X" => TW2.Space n
local notation "D" => closedBall (0 : TW2.Space n) 1
variable {g χ : TW2.Space n → ℝ} {K : Set (TW2.Space n)} {L : NNReal}

/-- The translation costs the Lipschitz constant of the cutoff times
the distance translated. No bound on the gradient of g is required. -/
private lemma shift_error (hg : Continuous g) (hi : Integrable g)
    (hK : IsCompact K) (hs : tsupport χ ⊆ K) (hl : LipschitzWith L χ)
    (v : X) (hv : ‖v‖ ≤ t) :
    (∫ x in K, χ x * (g (x+v) - g x)) ≤ L * t * ∫ x, |g x| := by
  have hc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hs
  have ha : Integrable (fun x => χ x * g (x+v)) :=
    (hl.continuous.mul (hg.comp (continuous_id'.add continuous_const))).integrable_of_hasCompactSupport
      hc.mul_right
  have hb : Integrable (fun x => χ x * g x) :=
    (hl.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hd : Integrable (fun x => χ (x-v) * g x) := by
    simpa only [sub_add_cancel] using
      (show Integrable (fun x => χ (x-v) * g ((x-v)+v)) from ha.comp_sub_right v)
  have hv' (x : X) : |χ (x-v) - χ x| ≤ L * t := by
    rw [← Real.dist_eq]
    refine (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))) _)]
  calc
    _ = (∫ x, χ (x-v) * g x) - (∫ x, χ x * g x) := by
      simp_rw [mul_sub]
      rw [integral_sub ha hb]
      congr 1
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x => χ (x-v) * g x) v)
    _ ≤ _ := by
      rw [← integral_sub hd hb, ← integral_const_mul]
      refine integral_mono (hd.sub hb) (hi.abs.const_mul _) (fun x => ?_)
      simp only [← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hv' x) (abs_nonneg _))

private def diff (χ : X → ℝ) (r t : ℝ) (g : X → ℝ) (x z : X) :=
  TW2.transition.q r z * (χ x * (g (x+t • z) - g x))

private lemma diff_integrable (hg : Continuous g) (hχ : Continuous χ) (hK : IsCompact K)
    (r t : ℝ) :
    Integrable (Function.uncurry (diff χ r t g))
      ((volume.restrict K).prod (volume.restrict D)) := by
  have hc : Continuous (Function.uncurry (diff χ r t g)) :=
    ((TW2.transition.cq r).comp continuous_snd).mul
      ((hχ.comp continuous_fst).mul
        ((hg.comp (continuous_fst.add ((continuous_const (y := t)).smul continuous_snd))).sub
          (hg.comp continuous_fst)))
  rw [Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact (hK.prod (isCompact_closedBall 0 1))

private lemma diff_mean (hg : Continuous g) (χ : X → ℝ) (r : ℝ) (ht : 0 < t) (x : X) :
    χ x * (TW2.meanAt r g x t - mass n r * g x) = ∫ z in D, diff χ r t g x z := by
  have hq : IntegrableOn (TW2.transition.q r) D volume :=
    (TW2.transition.cq r).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  rw [TW2.meanAt,mass,← integral_mul_const,
    ← integral_sub (wt_integrable hg.locallyIntegrable r x ht) (hq.mul_const _),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z _
  dsimp only [diff]
  ring

private lemma error_bound (hg : Continuous g) (hi : Integrable g) (ht : 0 < t)
    (hK : IsCompact K) (hs : tsupport χ ⊆ K) (hl : LipschitzWith L χ) :
    (∫ x in K, χ x * (TW2.meanAt r g x t - mass n r * g x)) ≤
      mass n r * (L * t * ∫ x, |g x|) := by
  have h := diff_integrable hg hl.continuous hK r t
  simp_rw [diff_mean hg χ r ht]
  refine (integral_integral_swap h).le.trans ?_
  rw [mass, ← integral_mul_const]
  have hq : IntegrableOn (TW2.transition.q r) D volume :=
    (TW2.transition.cq r).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  refine setIntegral_mono_on h.integral_prod_right (hq.mul_const _) measurableSet_closedBall ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hv : ‖t • z‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hz
  change (∫ x in K, diff χ r t g x z) ≤ _
  unfold diff
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shift_error hg hi hK hs hl _ hv) (TW2.weight_nonneg _ _)

private lemma mean_integrable_on (hg : Continuous g) (r t : ℝ) (hK : IsCompact K) :
    IntegrableOn (fun x => TW2.meanAt r g x t) K volume := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : X)).mp hK.isBounded
  exact (mean_integrable hg r t R).mono_set (hR.trans ball_subset_closedBall)

private lemma approximation {S U : Set X} {δ : ℝ}
    (hg : ContDiff ℝ 2 g) (hi : Integrable g) (hΔ : ∀ x ∈ U, 0 ≤ TW2.F 1 g x)
    (hK : IsCompact K) (hS : IsCompact S) (hKS : K ⊆ S) (hδ : cthickening δ S ⊆ U)
    (hs : tsupport χ ⊆ S) (hl : LipschitzWith L χ) (hp : ∀ x, 0 ≤ χ x)
    (he : ∀ x ∈ K, χ x = 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (ht1 : t ≤ δ) :
    (∫ x in K, |TW2.meanAt r g x t - mass n r * g x|) ≤
      mass n r * (L * t * ∫ x, |g x|) := by
  let d (x : X) := TW2.meanAt r g x t - mass n r * g x
  have hd : IntegrableOn d S volume :=
    (mean_integrable_on hg.continuous r t hS).sub (hi.const_mul _).integrableOn
  have hiχ : IntegrableOn (fun x => χ x * d x) S volume :=
    IntegrableOn.continuousOn_mul hl.continuous.continuousOn hd hS
  have hpos (x : X) (hx : x ∈ S) : 0 ≤ d x := by
    refine sub_nonneg.mpr (TW2.mean_lower hg hr hr1 x ht ?_)
    intro s hs' z hz
    exact hΔ _ (hδ (closedBall_subset_cthickening hx δ
      (scale_mem x hs'.1 (hs'.2.trans ht1) hz)))
  calc
    _ = ∫ x in K, χ x * d x := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      change |d x| = χ x * d x
      rw [abs_of_nonneg (hpos x (hKS hx)),he x hx,one_mul]
    _ ≤ ∫ x in S, χ x * d x := by
      refine setIntegral_mono_set hiχ ?_ (Eventually.of_forall hKS)
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact mul_nonneg (hp _) (hpos x hx)
    _ ≤ _ := error_bound hg.continuous hi ht hS hs hl

private lemma norm_compare {a b f g : X → ℝ} {M : ℝ} (hm : 0 < M)
    (ha : IntegrableOn a K volume) (hb : IntegrableOn b K volume)
    (hf : Integrable f) (hg : Integrable g) :
    M * (∫ x in K, |f x - g x|) ≤
      (∫ x in K, |a x - M * f x|) + (∫ x in K, |a x - b x|) +
      (∫ x in K, |b x - M * g x|) := by
  have h₁ : Integrable (fun x => |a x - M * f x|) (volume.restrict K) := (ha.sub (hf.const_mul M).integrableOn).abs
  have h₂ : Integrable (fun x => |a x - b x|) (volume.restrict K) := (ha.sub hb).abs
  have h₃ : Integrable (fun x => |b x - M * g x|) (volume.restrict K) := (hb.sub (hg.const_mul M).integrableOn).abs
  have h₄ : Integrable (fun x => |a x - M * f x| + |a x - b x|) (volume.restrict K) :=
    h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_add h₄ h₃,← integral_const_mul]
  refine integral_mono ((hf.sub hg).abs.const_mul M).integrableOn ((h₁.add h₂).add h₃) ?_
  intro x
  change M * |f x - g x| ≤ |a x - M * f x| + |a x - b x| + |b x - M * g x|
  rw [← abs_of_pos hm, ← abs_mul, mul_sub,abs_of_pos hm]
  refine (abs_sub_le _ (b x) _).trans (add_le_add_left ?_ _)
  rw [abs_sub_comm (a x) (M * f x)]
  exact abs_sub_le _ (a x) _

/-- Simultaneous convergence of smooth averages on balls implies the
local Cauchy property, since the approximation cost is uniform in i. -/
private lemma cauchy {g : ℕ → X → ℝ} {C : ℝ} {U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hr : 0 < r) (hr1 : r ≤ 1) (hm : 0 < mass n r)
    (hs : ∀ i, ContDiff ℝ 2 (g i)) (hi : ∀ i, Integrable (g i))
    (hb : ∀ i, (∫ x, |g i x|) ≤ C)
    (hΔ : ∀ᶠ i in atTop, ∀ x ∈ U, 0 ≤ TW2.F 1 (g i) x)
    (hw : ∀ m (R : ℝ), Tendsto (fun z : ℕ × ℕ =>
      ∫ x in ball 0 R, |TW2.meanAt r (g z.1) x (stepSize m) -
        TW2.meanAt r (g z.2) x (stepSize m)|) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => ∫ x in K, |g z.1 x - g z.2 x|) atTop (𝓝 0) := by
  obtain ⟨V,hV,hKV⟩ := TW2.inside_window hU hK hKU
  obtain ⟨W,χ,b,hW,hχ,hχW,hp,he,hb0,hbχ⟩ := TW2.cutoff_exists hU hV
  let S := closure W ∪ K
  have hS : IsCompact S := hW.compact.union hK
  have hχS : tsupport χ ⊆ S := (hχW.trans subset_closure).trans subset_union_left
  obtain ⟨δ,hδ,hδU⟩ := hS.exists_cthickening_subset_open hU (union_subset hW.inside hKU)
  have hL : LipschitzWith ⟨b,hb0⟩ χ :=
    lipschitzWith_of_nnNorm_fderiv_le (hχ.differentiable (by norm_num))
      (fun x => NNReal.coe_le_coe.mp (hbχ x))
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : X)).mp hK.isBounded
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun z =>
    h.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε hε
  have hstep : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun m => b * stepSize m * C) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hstep.const_mul b).mul_const C
  obtain ⟨m,hsmall,hm1⟩ := ((ht.eventually_lt_const (by linarith : 0 < ε/3)).and
    (hstep.eventually_lt_const hδ)).exists
  let A (i : ℕ) (x : X) := TW2.meanAt r (g i) x (stepSize m)
  have hA (i) : IntegrableOn (A i) (ball 0 R) volume :=
    (mean_integrable (hs i).continuous r (stepSize m) R).mono_set ball_subset_closedBall
  have err (i) (h : ∀ x ∈ U, 0 ≤ TW2.F 1 (g i) x) :
      (∫ x in K, |A i x - mass n r * g i x|) < mass n r * (ε/3) :=
    (approximation (hs i) (hi i) h hK hS subset_union_right hδU hχS hL
      (fun x => (hp x).1) (fun x hx => he x (hKV hx)) hr hr1 (stepSize_pos m) hm1.le).trans_lt
      (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (hb i)
        (mul_nonneg hb0 (stepSize_pos m).le)).trans_lt hsmall) hm)
  filter_upwards [fst_top.eventually hΔ,snd_top.eventually hΔ,
    (hw m R).eventually_lt_const (by positivity : 0 < mass n r * (ε/3))] with z hx hy hz
  apply lt_of_mul_lt_mul_left _ hm.le
  refine (norm_compare hm ((hA z.1).mono_set hR) ((hA z.2).mono_set hR)
    (hi z.1) (hi z.2)).trans_lt ?_
  have hz' : (∫ x in K, |A z.1 x - A z.2 x|) < mass n r * (ε/3) :=
    lt_of_le_of_lt (setIntegral_mono_set ((hA z.1).sub (hA z.2)).abs
      (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall hR)) hz
  linarith only [err _ hx,err _ hy,hz']

/-- Cut off each function inside the open set and preserve its values
and the Laplacian inequality near the given compact subset. -/
private theorem extend {S V : Set X} {p : X → ℝ}
    (hS : IsCompact S) (hV : IsOpen V) (hVS : V ⊆ S)
    (hχ : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ S)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x ∈ V, χ x = 1)
    (hp : ∀ x ∈ S, ContDiffAt ℝ 2 p x ∧ 0 ≤ TW2.F 1 p x) :
    ∃ g : X → ℝ, ContDiff ℝ 2 g ∧ Integrable g ∧
      (∫ x, |g x|) ≤ (∫ x in S, |p x|) ∧
      ∀ x ∈ V, g x = p x ∧ 0 ≤ TW2.F 1 g x := by
  have hp' : ContinuousOn p S := fun x hx => (hp x hx).1.continuousAt.continuousWithinAt
  have hi : IntegrableOn p S volume := hp'.integrableOn_compact hS
  let g := fun x => χ x * p x
  have hgs : tsupport g ⊆ S := tsupport_mul_subset_left.trans hs
  have hc : HasCompactSupport g := hS.of_isClosed_subset (isClosed_tsupport _) hgs
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ S
    · exact hχ.contDiffAt.mul (hp x hx).1
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hgs h))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  refine ⟨g,hg,hgi,?_,?_⟩
  · have hout (x) (hx : x ∉ S) : |g x| = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (f := g) (fun h => hx (hgs h)),abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    apply setIntegral_mono_on hgi.abs.integrableOn hi.abs hS.measurableSet
    intro x _
    simp only [g,abs_mul,abs_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb x).2
  · intro x hx
    have he : g =ᶠ[𝓝 x] p := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact show χ y * p y = p y by rw [hone y hy,one_mul]
    refine ⟨he.eq_of_nhds,?_⟩
    unfold TW2.F TW2.hess
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact (hp _ (hVS hx)).2

variable {U : Set (TW2.Space n)} {p : ℕ → TW2.Space n → ℝ}
    (ho : IsOpen U)
    (hp : ∀ S : Set (TW2.Space n), IsCompact S → S ⊆ U → ∀ᶠ i in atTop, ∀ x ∈ S,
      ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x)
    (hb : ∀ S : Set (TW2.Space n), IsCompact S → S ⊆ U →
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in S, |p i x|) ≤ C)

include ho hp hb in
private lemma extensions (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set X) (C : ℝ) (g : ℕ → X → ℝ), IsOpen V ∧ K ⊆ V ∧
    (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, Integrable (g i)) ∧
    (∀ i, (∫ x, |g i x|) ≤ C) ∧ ∀ᶠ i in atTop, ∀ x ∈ V,
      g i x = p i x ∧ 0 ≤ TW2.F 1 (g i) x := by
  classical
  obtain ⟨V,hV,hKV⟩ := TW2.inside_window ho hK hKU
  obtain ⟨W,φ,_,hW,hφ,hs,hbφ,hone,_⟩ := TW2.cutoff_exists ho hV
  let S := closure W ∪ closure V
  have hS : IsCompact S := hW.compact.union hV.compact
  have hSU : S ⊆ U := union_subset hW.inside hV.inside
  have hVS : V ⊆ S := subset_closure.trans subset_union_right
  have hφS : tsupport φ ⊆ S := (hs.trans subset_closure).trans subset_union_left
  obtain ⟨C,hC⟩ := hb S hS hSU
  let P (i : ℕ) := (∀ x ∈ S, ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x) ∧
    (∫ x in S, |p i x|) ≤ C
  have hP : ∀ᶠ i in atTop, P i := (hp S hS hSU).and hC
  have hex (i : ℕ) : ∃ g : X → ℝ, ContDiff ℝ 2 g ∧ Integrable g ∧
      (∫ x, |g x|) ≤ |C| ∧ (P i → ∀ x ∈ V, g x = p i x ∧ 0 ≤ TW2.F 1 g x) := by
    by_cases h : P i
    · obtain ⟨g,hg,hi,hl,he⟩ := extend hS hV.isOpen hVS hφ hφS hbφ hone h.1
      exact ⟨g,hg,hi,hl.trans (h.2.trans (le_abs_self _)),fun _ => he⟩
    · exact ⟨fun _ => 0, contDiff_const, integrable_zero _ _ _,
        by simp,fun hh => (h hh).elim⟩
  choose g hg hi hl he using hex
  exact ⟨V,|C|,g,hV.isOpen,hKV,hg,hi,hl,hP.mono he⟩

include ho hp hb in
private lemma compact : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ K : Set X, IsCompact K → K ⊆ U →
    Tendsto (fun z : ℕ × ℕ =>
      ∫ x in K, |p (φ z.1) x - p (φ z.2) x|) atTop (𝓝 0) := by
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let A (l : ℕ) := Subtype.val '' E l
  have hA (l : ℕ) : IsCompact (A l) := (E.isCompact l).image continuous_subtype_val
  have hAU (l : ℕ) : A l ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  choose V C g hV hAV hs hi hl he using fun l => extensions ho hp hb (hA l) (hAU l)
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight n
  obtain ⟨φ,hφ,hw⟩ := compact_means hr hr1 (fun l i => (hs l i).continuous) hi hl
  refine ⟨φ,hφ,?_⟩
  intro K hK hKU
  have hc : IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,inter_eq_self_of_subset_right hKU]
    exact hK
  obtain ⟨l,hlK⟩ := E.exists_superset_of_isCompact hc
  have hKV : K ⊆ V l := fun x hx => hAV l ⟨⟨x,hKU hx⟩,hlK hx,rfl⟩
  have hE := hφ.tendsto_atTop.eventually (he l)
  have hΔ : ∀ᶠ i in atTop, ∀ x ∈ V l, 0 ≤ TW2.F 1 (g l (φ i)) x := by
    filter_upwards [hE] with i hi'
    exact fun x hx => (hi' x hx).2
  have ht := cauchy hK (hV l) hKV hr hr1 (show 0 < mass n r from hm)
    (fun i => hs l (φ i)) (fun i => hi l (φ i)) (fun i => hl l (φ i)) hΔ (hw l)
  apply ht.congr'
  filter_upwards [fst_top.eventually hE,snd_top.eventually hE] with z h₁ h₂
  refine setIntegral_congr_fun hK.measurableSet ?_
  intro x hx
  simp only [(h₁ x (hKV hx)).1,(h₂ x (hKV hx)).1]

end CompactInterior

open TW2Bridge

/-- Local L¹ precompactness of smooth k-convex functions with locally
bounded L¹ norms on an arbitrary open set, including sequences given
on successively larger interior domains. -/
theorem smooth_compact {n k : ℕ} {Ω : Set (Point n)} (hk : 1 ≤ k) (_hkn : k ≤ n)
    (ho : IsOpen Ω) {p : ℕ → Point n → ℝ}
    (hp : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ 2 (p i) x ∧ closedCone k (hessian (p i) x))
    (hb : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in K, |p i x|) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K : Set (Point n), IsCompact K → K ⊆ Ω →
    Tendsto (fun z : ℕ × ℕ => ∫ x in K, |p (φ z.1) x - p (φ z.2) x|) atTop (𝓝 0) := by
  let U := coord n ⁻¹' Ω
  let q (i : ℕ) := p i ∘ coord n
  have hU : IsOpen U := ho.preimage (coord n).continuous
  have hq (S : Set (TW2.Space n)) (hS : IsCompact S) (hSU : S ⊆ U) :
      ∀ᶠ i in atTop, ∀ x ∈ S, ContDiffAt ℝ 2 (q i) x ∧ 0 ≤ TW2.F 1 (q i) x := by
    filter_upwards [hp _ (hS.image (coord n).continuous) (image_subset_iff.mpr hSU)] with i hi
    intro x hx
    obtain ⟨ha,hc⟩ := hi _ (mem_image_of_mem _ hx)
    refine ⟨ha.comp x (coord n).contDiff.contDiffAt,?_⟩
    rw [show q i = p i ∘ coord n from rfl, F_comp]
    exact hc 1 le_rfl hk
  have eq (f : Point n → ℝ) (K : Set (Point n)) (hK : IsCompact K) :
      (∫ x in coord n ⁻¹' K, f (coord n x)) = ∫ y in K, f y :=
    ((coord_volume n).restrict_preimage hK.measurableSet).integral_comp
      (coord n).toHomeomorph.measurableEmbedding f
  have hc (S : Set (TW2.Space n)) (hS : IsCompact S) (hSU : S ⊆ U) :
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in S, |q i x|) ≤ C := by
    have hK := hS.image (coord n).continuous
    obtain ⟨C,hC⟩ := hb _ hK (image_subset_iff.mpr hSU)
    refine ⟨C,?_⟩
    filter_upwards [hC] with i hi
    have e := eq (fun y => |p i y|) _ hK
    rw [preimage_image_eq _ (coord n).injective] at e
    exact e.trans_le hi
  obtain ⟨φ,hφ,ht⟩ := CompactInterior.compact hU hq hc
  refine ⟨φ,hφ,?_⟩
  intro K hK hKΩ
  have hS : IsCompact (coord n ⁻¹' K) := (coord n).toHomeomorph.isCompact_preimage.mpr hK
  apply (ht _ hS (preimage_mono hKΩ)).congr'
  exact Eventually.of_forall fun z => eq (fun y => |p (φ z.1) y - p (φ z.2) y|) K hK

end Hessian.Verified
