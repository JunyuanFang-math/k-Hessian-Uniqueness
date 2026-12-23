import SectionFive

/-! Local identification of the upper relaxed limit by submean estimates
and Lebesgue differentiation, following WindowSubmean and WindowUpper.
The L¹ estimates are used on a single compact neighborhood at a time. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.Closure
open Reg

private theorem local_submean {n : ℕ} {u : TW2.Space n → ℝ} {x : TW2.Space n}
    {r R : ℝ} (hu : ∀ z ∈ ball x R, ContDiffAt ℝ 2 u z ∧ 0 ≤ TW2.F 1 u z)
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
    · exact hφ.contDiffAt.mul (hu z hz).1
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hW.sub (hgs h)))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have he (y) (hy : y ∈ ball x r) : g y = u y := by simp [g, hone _ hy]
  have hf (y) (hy : y ∈ ball x r) : 0 ≤ TW2.F 1 g y := by
    have h : g =ᶠ[𝓝 y] u := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact he z hz
    unfold TW2.F TW2.hess
    rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact (hu y (hV.sub hy)).2
  have hmean := TW2.average_lower x hr hg hf
  rwa [he x (mem_ball_self hr), setIntegral_congr_fun measurableSet_ball he] at hmean

variable {n : ℕ}
local notation "Y" => TW2.Space n
private theorem oscillation_bound {x y : Y} {r : ℝ} {K : Set Y} (hr : 0 < r)
    (hy : y ∈ ball x (r/2)) (hR : closedBall x r ⊆ K)
    {u f : Y → ℝ} (hu : IntegrableOn u K volume)
    (hf : Integrable f volume)
    (hs : volume.real (ball y (r/2)) * u y ≤ ∫ z in ball y (r/2), u z)
    (c : ℝ) :
    volume.real (ball x (r/2)) * (u y - c) ≤
      (∫ z in K, |u z - f z|) + ∫ z in closedBall x r, |f z - c| := by
  let S := ball y (r/2)
  have hsx : S ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x,mem_ball.mp hz,mem_ball.mp hy])
  have hsR := hsx.trans hR
  have hi : IntegrableOn f K volume := hf.integrableOn
  have h₁ : IntegrableOn (fun z => |u z - f z|) K volume := (hu.sub hi).abs
  have hc : IntegrableOn (fun _ : Y => c) (closedBall x r) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have h₂ : IntegrableOn (fun z => |f z - c|) (closedBall x r) volume :=
    (hf.integrableOn.sub hc).abs
  have hvol : volume.real (ball x (r/2)) = volume.real S := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x (half_pos hr),
      Measure.addHaar_ball_of_pos volume y (half_pos hr)]
  calc
    _ ≤ ∫ z in S, u z - c := by
      rw [integral_sub (hu.mono_set hsR) (hc.mono_set hsx),
        setIntegral_const, smul_eq_mul, hvol, mul_sub]
      exact sub_le_sub hs le_rfl
    _ ≤ ∫ z in S, |u z - f z| + |f z - c| := by
      apply integral_mono ((hu.mono_set hsR).sub (hc.mono_set hsx))
        ((h₁.mono_set hsR).add (h₂.mono_set hsx))
      exact fun z => (le_abs_self _).trans (abs_sub_le _ (f z) _)
    _ ≤ _ := by
      rw [integral_add (h₁.mono_set hsR) (h₂.mono_set hsx)]
      exact add_le_add
        (setIntegral_mono_set h₁ (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ h => hsR h))
        (setIntegral_mono_set h₂ (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ h => hsx h))

variable {p : ℕ → TW2.Space n → ℝ} {f : TW2.Space n → ℝ} {K : Set (TW2.Space n)}
variable (hK : IsCompact K)
    (hp : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x)
    (hi : Integrable f volume)
    (hl : Tendsto (fun i => ∫ y in K, |p i y - f y|) atTop (𝓝 0))

include hK hp hi hl in
private theorem local_bound (x : Y) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x (2*r) ⊆ K) (c : ℝ) :
    relaxed p x ≤ ↑(c + (volume.real (ball x (r/2)))⁻¹ *
      ∫ z in closedBall x r, |f z - c|) := by
  let V := volume.real (ball x (r/2))
  have hv : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume x (half_pos hr)).ne' measure_ball_lt_top.ne
  let A := ∫ z in closedBall x r, |f z - c|
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real h
  have hb₁ : c + V⁻¹ * A < b := EReal.coe_lt_coe_iff.mp hb
  have hb₂ : 0 < V * (b-c) - A :=
    sub_pos.mpr ((inv_mul_lt_iff₀ hv).mp (by linarith only [hb₁] : V⁻¹ * A < b-c))
  apply hb'.not_ge
  apply relaxed_le
  refine ⟨ball x (r/2),ball_mem_nhds _ (half_pos hr),?_⟩

  filter_upwards [hp, hl.eventually_lt_const hb₂] with i hw herr y hy
  have hcont : ContinuousOn (p i) K := fun z hz =>
    (hw z hz).1.continuousAt.continuousWithinAt
  have hu : IntegrableOn (p i) K volume := hcont.integrableOn_compact hK
  have hw' : ∀ z ∈ ball y r, ContDiffAt ℝ 2 (p i) z ∧ 0 ≤ TW2.F 1 (p i) z := by
    intro z hz
    apply hw
    apply hsub
    apply mem_closedBall.mpr
    linarith [dist_triangle z y x,mem_ball.mp hz,mem_ball.mp hy]
  have hs := local_submean hw' (half_pos hr) (half_lt_self hr)
  have hest : V * (p i y - c) ≤ (∫ z in K, |p i z - f z|) + A :=
    oscillation_bound hr hy ((closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans hsub)
      hu hi hs c
  have hle : p i y - c ≤ b - c := le_of_mul_le_mul_left (by linarith only [hest,herr]) hv
  linarith only [hle]

include hK hp hi hl in
private theorem local_identification :
    (∀ x ∈ interior K, relaxed p x ≠ ⊤) ∧
    ∀ᵐ x ∂volume, x ∈ interior K → relaxed p x = ↑(f x) := by
  constructor
  · intro x hx
    obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
      (mem_interior_iff_mem_nhds.mp hx)
    exact ((local_bound hK hp hi hl x (half_pos hδ)
      (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]) 0).trans_lt (EReal.coe_lt_top _)).ne
  have had : ∀ᶠ i in atTop, IntegrableOn (p i) K volume := by
    filter_upwards [hp] with i hw
    have hc : ContinuousOn (p i) K := fun z hz =>
      (hw z hz).1.continuousAt.continuousWithinAt
    exact hc.integrableOn_compact hK
  obtain ⟨m,hm⟩ := eventually_atTop.mp had
  have ht := tendsto_add_atTop_nat m
  obtain ⟨φ,hφ,hx⟩ := Liouville.subsequence (P := volume.restrict K)
    (f := fun i => p (i+m)) hi.integrableOn (fun i => hm _ (Nat.le_add_left _ _)) (hl.comp ht)
  let v := Besicovitch.vitaliFamily (volume : Measure Y)
  filter_upwards [(ae_restrict_iff' hK.measurableSet).mp hx,
    v.ae_tendsto_average_norm_sub hi.locallyIntegrable] with x hlo hx
  intro hmem
  refine le_antisymm ?_ (subseq_le_relaxed (p := p) (x := x) (ht.comp hφ.tendsto_atTop)
    (hlo (interior_subset hmem)))
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hmem)
  let C := (2:ℝ)^Module.finrank ℝ Y
  have ht := ((hx.comp (Besicovitch.tendsto_filterAt volume x)).const_mul C).const_add (f x)
  simp only [mul_zero, add_zero] at ht
  apply ge_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hδ))] with r hr hrδ
  have hr' : 0 < r := hr
  have hvol : volume.real (closedBall x r) = C * volume.real (ball x (r/2)) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hr'.le,
      Measure.addHaar_ball_of_pos volume x (half_pos hr'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    unfold C
    rw [← mul_assoc, ← mul_pow, show 2 * (r / 2) = r by ring]
  simp only [Function.comp_apply, Real.norm_eq_abs, setAverage_eq, smul_eq_mul,hvol]
  have hC : 0 < C := by unfold C; positivity
  have hrd : r < δ / 2 := hrδ
  convert local_bound hK hp hi hl x hr'
    ((closedBall_subset_closedBall (by linarith : 2*r ≤ δ)).trans hsub) (f x) using 1
  congr 2
  rw [mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]

/-- The estimates on compact neighborhoods give a representative on the open set. -/
theorem euclidean_identification {U : Set Y} (ho : IsOpen U)
    (hs : ∀ K : Set Y, IsCompact K → K ⊆ U → ∀ᶠ i in atTop,
      ∀ x ∈ K, ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x)
    (hf : ∀ K : Set Y, IsCompact K → K ⊆ U → IntegrableOn f K volume)
    (he : ∀ K : Set Y, IsCompact K → K ⊆ U →
      Tendsto (fun i => ∫ x in K, |p i x - f x|) atTop (𝓝 0)) :
    (∀ x ∈ U, relaxed p x ≠ ⊤) ∧ ∀ᵐ x ∂volume.restrict U, relaxed p x = ↑(f x) := by
  have patch (L : Set Y) (hL : IsCompact L) (hLU : L ⊆ U) :
      (∀ x ∈ L, relaxed p x ≠ ⊤) ∧ ∀ᵐ x ∂volume.restrict L, relaxed p x = ↑(f x) := by
    obtain ⟨Q,hQ,hLQ,hQU⟩ := exists_compact_between hL ho hLU
    let g := Q.indicator f
    have hg : Integrable g volume := (hf Q hQ hQU).integrable_indicator hQ.measurableSet
    have eq (y) (hy : y ∈ Q) : g y = f y := indicator_of_mem hy _
    have ht : Tendsto (fun i => ∫ x in Q, |p i x - g x|) atTop (𝓝 0) := by
      refine (he Q hQ hQU).congr' (Eventually.of_forall fun i => ?_)
      exact setIntegral_congr_fun hQ.measurableSet (fun y hy => by rw [eq y hy])
    obtain ⟨hfin,hae⟩ := local_identification hQ (hs Q hQ hQU) hg ht
    refine ⟨fun x hx => hfin x (hLQ hx), (ae_restrict_iff' hL.measurableSet).mpr ?_⟩
    filter_upwards [hae] with x hx hx'
    rw [hx (hLQ hx'),eq x (interior_subset (hLQ hx'))]
  constructor
  · intro x hx
    exact (patch {x} isCompact_singleton (singleton_subset_iff.mpr hx)).1 x rfl
  · let _ := ho.locallyCompactSpace
    have hc : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨D,hD,hcov⟩ := hc
    rw [← hcov,ae_restrict_iUnion_iff]
    intro j
    exact (patch (D j) (hD j) (hcov ▸ subset_iUnion D j)).2

end Hessian.Verified.Closure
