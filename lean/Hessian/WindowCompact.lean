import Hessian.WindowMeans

/-! The compactness step of Lemma 4.1. Smoothness is only required
eventually on each ball. The auxiliary cutoffs never change the functions
on the balls used to estimate the limit. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Reg
namespace Window
variable {n : ℕ} {R r : ℝ}
local notation "X" => TW2.Space n

/-- Extend across the boundary with a smooth cutoff on a larger ball.
Only the sign of the Laplacian on the inner ball is needed. -/
private theorem extend {p : X → ℝ}
    (hp : ∀ x ∈ ball 0 (R+5), ContDiffAt ℝ 2 p x ∧ 0 ≤ TW2.F 1 p x) :
    ∃ g : X → ℝ, ContDiff ℝ 2 g ∧ Integrable g ∧
      (∫ x, |g x|) ≤ (∫ x in ball 0 (R+4), |p x|) ∧
      ∀ x ∈ ball 0 (R+3), g x = p x ∧ 0 ≤ TW2.F 1 g x := by
  let U := ball (0 : X) (R+4)
  let V := ball (0 : X) (R+3)
  have hV : TW2.Interior V U := ⟨isOpen_ball,isCompact_closure_ball,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hm : closedBall (0 : X) (R+4) ⊆ ball 0 (R+5) :=
    closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn p (closedBall 0 (R+4)) :=
    fun x hx => (hp x (hm hx)).1.continuousAt.continuousWithinAt
  have hi : IntegrableOn p U volume :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨W,φ,_,hW,hφ,hs,hb,hone,_⟩ := TW2.cutoff_exists isOpen_ball hV
  let g := fun x => φ x * p x
  have hgs : tsupport g ⊆ W := tsupport_mul_subset_left.trans hs
  have hc : HasCompactSupport g :=
    hW.compact.of_isClosed_subset (isClosed_tsupport _) (hgs.trans subset_closure)
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hφ.contDiffAt.mul (hp _ (hm (ball_subset_closedBall hx))).1
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hW.sub (hgs h)))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  refine ⟨g,hg,hgi,?_,?_⟩
  · have hout (x) (hx : x ∉ U) : |g x| = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (f := g) (fun h => hx (hW.sub (hgs h))),abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    apply setIntegral_mono_on hgi.abs.integrableOn hi.abs measurableSet_ball
    intro x _
    simp only [g,abs_mul,abs_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb x).2
  · intro x hx
    have he : g =ᶠ[𝓝 x] p := by
      filter_upwards [hV.isOpen.mem_nhds hx] with y hy
      exact show φ y * p y = p y by rw [hone y hy,one_mul]
    refine ⟨he.eq_of_nhds,?_⟩
    unfold TW2.F TW2.hess
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact (hp _ (hm (ball_subset_closedBall (hV.sub hx)))).2

private lemma norm_compare {a b f g : X → ℝ} {M : ℝ} (hm : 0 < M)
    (ha : IntegrableOn a (ball 0 R) volume) (hb : IntegrableOn b (ball 0 R) volume)
    (hf : Integrable f) (hg : Integrable g) :
    M * (∫ x in ball 0 R, |f x - g x|) ≤
      (∫ x in ball 0 R, |a x - M * f x|) + (∫ x in ball 0 R, |a x - b x|) +
      (∫ x in ball 0 R, |b x - M * g x|) := by
  have h₁ : Integrable (fun x => |a x - M * f x|) (volume.restrict (ball 0 R)) := (ha.sub (hf.const_mul M).integrableOn).abs
  have h₂ : Integrable (fun x => |a x - b x|) (volume.restrict (ball 0 R)) := (ha.sub hb).abs
  have h₃ : Integrable (fun x => |b x - M * g x|) (volume.restrict (ball 0 R)) := (hb.sub (hg.const_mul M).integrableOn).abs
  have h₄ : Integrable (fun x => |a x - M * f x| + |a x - b x|) (volume.restrict (ball 0 R)) :=
    h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_add h₄ h₃,← integral_const_mul]
  refine integral_mono ((hf.sub hg).abs.const_mul M).integrableOn ((h₁.add h₂).add h₃) ?_
  intro x
  change M * |f x - g x| ≤ |a x - M * f x| + |a x - b x| + |b x - M * g x|
  rw [← abs_of_pos hm, ← abs_mul, mul_sub,abs_of_pos hm]
  refine (abs_sub_le _ (b x) _).trans (add_le_add_left ?_ _)
  rw [abs_sub_comm (a x) (M * f x)]
  exact abs_sub_le _ (a x) _

private lemma cauchy {g : ℕ → X → ℝ} {C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : 0 < mass n r) (hs : ∀ i, ContDiff ℝ 2 (g i)) (hi : ∀ i, Integrable (g i))
    (hb : ∀ i, (∫ x, |g i x|) ≤ C)
    (hΔ : ∀ᶠ i in atTop, ∀ x ∈ ball 0 (R+3), 0 ≤ TW2.F 1 (g i) x)
    (hw : ∀ m, Tendsto (fun z : ℕ × ℕ =>
      ∫ x in ball 0 R, |TW2.meanAt r (g z.1) x (stepSize m) -
        TW2.meanAt r (g z.2) x (stepSize m)|) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => ∫ x in ball 0 R, |g z.1 x - g z.2 x|) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun z =>
    h.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε he
  have ht : Tendsto (fun m => stepSize m * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto stepSize atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mul_const C
  obtain ⟨m,hsmall⟩ := (ht.eventually_lt_const (by linarith : 0 < ε/3)).exists
  have hm1 : stepSize m ≤ 1 := (stepSize_anti (Nat.zero_le m)).trans (by simp [stepSize])
  let A (i : ℕ) (x : X) := TW2.meanAt r (g i) x (stepSize m)
  have hA (i) : IntegrableOn (A i) (ball 0 R) volume :=
    (mean_integrable (hs i).continuous r (stepSize m) R).mono_set ball_subset_closedBall
  have err (i) (h : ∀ x ∈ ball 0 (R+3), 0 ≤ TW2.F 1 (g i) x) :
      (∫ x in ball 0 R, |A i x - mass n r * g i x|) < mass n r * (ε/3) :=
    (approximation (hs i) (hi i) h hr hr1 (stepSize_pos m) hm1).trans_lt
      (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (hb i)
        (stepSize_pos m).le).trans_lt hsmall) hm)
  filter_upwards [fst_top.eventually hΔ,snd_top.eventually hΔ,
    (hw m).eventually_lt_const (by positivity : 0 < mass n r * (ε/3))] with z hx hy hz
  apply lt_of_mul_lt_mul_left _ hm.le
  refine (norm_compare hm (hA z.1) (hA z.2) (hi z.1) (hi z.2)).trans_lt ?_
  change (∫ x in ball 0 R, |A z.1 x - A z.2 x|) < _ at hz
  linarith only [err _ hx,err _ hy,hz]

variable {p : ℕ → TW2.Space n → ℝ}
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, ∀ x ∈ ball 0 R,
      ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x)
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in ball 0 R, |p i x|) ≤ C)

include hp hb in
private lemma extensions (l : ℕ) : ∃ (C : ℝ) (g : ℕ → X → ℝ),
    (∀ i, ContDiff ℝ 2 (g i)) ∧ (∀ i, Integrable (g i)) ∧
    (∀ i, (∫ x, |g i x|) ≤ C) ∧ ∀ᶠ i in atTop, ∀ x ∈ ball 0 ((l:ℝ)+3),
      g i x = p i x ∧ 0 ≤ TW2.F 1 (g i) x := by
  classical
  obtain ⟨C,hC⟩ := hb (l+4) (by positivity)
  let P (i : ℕ) := (∀ x ∈ ball 0 ((l:ℝ)+5), ContDiffAt ℝ 2 (p i) x ∧ 0 ≤ TW2.F 1 (p i) x) ∧
    (∫ x in ball 0 ((l:ℝ)+4), |p i x|) ≤ C
  have hP : ∀ᶠ i in atTop, P i := (hp (l+5) (by positivity)).and hC
  have hex (i : ℕ) : ∃ g : X → ℝ, ContDiff ℝ 2 g ∧ Integrable g ∧
      (∫ x, |g x|) ≤ |C| ∧ (P i → ∀ x ∈ ball 0 ((l:ℝ)+3), g x = p i x ∧ 0 ≤ TW2.F 1 g x) := by
    by_cases h : P i
    · obtain ⟨g,hs,hi,hl,he⟩ := extend (R := (l:ℝ)) h.1
      exact ⟨g,hs,hi,hl.trans (h.2.trans (le_abs_self _)),fun _ => he⟩
    · exact ⟨fun _ => 0, contDiff_const, integrable_zero _ _ _,
        by simp,fun hh => (h hh).elim⟩
  choose g hs hi hl he using hex
  exact ⟨|C|,g,hs,hi,hl,hP.mono he⟩

include hp hb in
lemma compact : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, 0 < R →
    Tendsto (fun z : ℕ × ℕ =>
      ∫ x in ball 0 R, |p (φ z.1) x - p (φ z.2) x|) atTop (𝓝 0) := by
  choose C g hs hi hl he using extensions hp hb
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight n
  obtain ⟨φ,hφ,hw⟩ := compact_means hr hr1 (fun l i => (hs l i).continuous) hi hl
  refine ⟨φ,hφ,?_⟩
  intro R _
  obtain ⟨l,hlR⟩ := exists_nat_gt R
  have hE := hφ.tendsto_atTop.eventually (he l)
  have hΔ : ∀ᶠ i in atTop, ∀ x ∈ ball 0 (R+3), 0 ≤ TW2.F 1 (g l (φ i)) x := by
    filter_upwards [hE] with i hi'
    exact fun x hx => (hi' x (ball_subset_ball (by linarith) hx)).2
  have ht := cauchy hr hr1 (show 0 < mass n r from hm)
    (fun i => hs l (φ i)) (fun i => hi l (φ i)) (fun i => hl l (φ i)) hΔ (fun m => hw l m R)
  apply ht.congr'
  filter_upwards [fst_top.eventually hE,snd_top.eventually hE] with z h₁ h₂
  refine setIntegral_congr_fun measurableSet_ball ?_
  intro x hx
  have hx' : x ∈ ball 0 ((l:ℝ)+3) := ball_subset_ball (by linarith) hx
  simp only [(h₁ x hx').1,(h₂ x hx').1]

end Window

open Conditional ClassicalBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "V" => TW2.Space (Fintype.card (Unit ⊕ ι))

omit [DecidableEq ι] in
private theorem ball_transfer (g : Y → ℝ) (R : ℝ) :
    (∫ x in ball (0 : V) R, g (changeBasis ι x)) = ∫ y in ball 0 R, g y := by
  have h := (changeBasis ι).measurePreserving.restrict_preimage
    (show MeasurableSet (ball (0 : Y) R) from measurableSet_ball)
  rw [LinearIsometryEquiv.preimage_ball, map_zero] at h
  exact h.integral_comp (changeBasis ι).toHomeomorph.measurableEmbedding g

/-- Lemma 4.1, local L¹ compactness on expanding windows. -/
theorem window_compact (hk : 1 ≤ k) (_hkn : k ≤ N) {p : ℕ → Y → ℝ}
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i))
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop, (∫ y in ball 0 R, |p i y|) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, 0 < R →
      Tendsto (fun z : ℕ × ℕ =>
        ∫ y in ball 0 R, |p (φ z.1) y - p (φ z.2) y|) atTop (𝓝 0) := by
  let q := fun i => p i ∘ changeBasis ι
  have hc (R : ℝ) (hR : 0 < R) : ∀ᶠ i in atTop, ∀ x ∈ ball 0 R,
      ContDiffAt ℝ 2 (q i) x ∧ 0 ≤ TW2.F 1 (q i) x := by
    filter_upwards [hp R hR] with i hi
    intro x hx
    have hx' : changeBasis ι x ∈ ball 0 R := by
      simpa only [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map] using hx
    obtain ⟨hs,ha⟩ := hi _ hx'
    refine ⟨hs.comp x (changeBasis ι).contDiff.contDiffAt,?_⟩
    rw [TW2.F,show q i = p i ∘ changeBasis ι from rfl,changeBasis_H,
      TW2Bridge.minors_eq_sigma]
    exact ha.2 1 le_rfl hk
  have hd (R : ℝ) (hR : 0 < R) :
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in ball 0 R, |q i x|) ≤ C := by
    obtain ⟨C,hC⟩ := hb R hR
    refine ⟨C,?_⟩
    filter_upwards [hC] with i hi
    exact (ball_transfer (fun y => |p i y|) R).trans_le hi
  obtain ⟨φ,hφ,h⟩ := Window.compact hc hd
  refine ⟨φ,hφ,fun R hR => (h R hR).congr' ?_⟩
  exact Eventually.of_forall fun z =>
    ball_transfer (fun y => |p (φ z.1) y - p (φ z.2) y|) R

end Hessian.Reg
