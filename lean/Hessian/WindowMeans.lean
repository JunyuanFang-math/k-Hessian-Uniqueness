import Hessian.WindowError

/-! Simultaneous compactness of smooth radial averages at countably many
scales. At each fixed scale, uniform continuity of the kernel controls
the error in replacing the center by one in a countable dense set. -/
open MeasureTheory Set Filter Metric Topology TopologicalSpace
noncomputable section
namespace Hessian.Reg.Window

variable {n : ℕ} {r t C : ℝ}
local notation "X" => TW2.Space n
variable {g : TW2.Space n → ℝ}

private def kernel (r t : ℝ) (y : X) :=
  (t^n)⁻¹ * TW2.transition.q r (t⁻¹ • y)

private lemma kernel_cont (r t : ℝ) : Continuous (kernel (n := n) r t) :=
  continuous_const.mul ((TW2.transition.cq r).comp ((continuous_const (y := t⁻¹)).smul continuous_id'))

private lemma kernel_compact (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) :
    HasCompactSupport (kernel (n := n) r t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : X) t) (fun y hy => ?_)
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  have hq : r ≤ ‖t⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    exact hr1.trans ((le_inv_mul_iff₀ ht).mpr (by simpa using h.le))
  exact hy (by rw [kernel, (TW2.transition.outside hr _ hq).2,mul_zero])

private lemma kernel_formula (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (g : X → ℝ) (x : X) :
    TW2.meanAt r g x t = ∫ y, kernel r t (y-x) * g y := by
  have hout (z : X) (hz : z ∉ closedBall (0 : X) 1) :
      TW2.transition.q r z * g (x + t • z) = 0 := by
    rw [mem_closedBall,dist_zero_right,not_le] at hz
    exact mul_eq_zero_of_left (TW2.transition.outside hr _ (hr1.trans hz.le)).2 _
  rw [TW2.meanAt,setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← integral_add_left_eq_self (fun y => kernel r t (y-x) * g y) x]
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y : X => TW2.transition.q r (t⁻¹ • y) * g (x+y)) t (hR := ht.le)
  simpa only [kernel,add_sub_cancel_left,mul_assoc,integral_const_mul, inv_smul_smul₀ ht.ne',
    smul_eq_mul,show Module.finrank ℝ X = n by simp [TW2.Space]] using h

private lemma test_bound {q : X → ℝ} (hq : Continuous q) {B : ℝ} (hb : ∀ y, |q y| ≤ B)
    (hi : Integrable g) (hc : (∫ y, |g y|) ≤ C) :
    |∫ y, q y * g y| ≤ B * C := by
  have hB := (abs_nonneg _).trans (hb 0)
  have h := hi.bdd_mul hq.aestronglyMeasurable (Eventually.of_forall fun y => hb y)
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, B * |g y| := by
      apply integral_mono h.abs (hi.abs.const_mul B)
      intro y
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hc hB

private lemma mean_bound (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (C : ℝ) :
    ∃ B : ℝ, ∀ g : TW2.Space n → ℝ, Integrable g → (∫ x, |g x|) ≤ C →
      ∀ x, |TW2.meanAt r g x t| ≤ B := by
  have hq := kernel_cont (n := n) r t
  obtain ⟨B,hB⟩ := (kernel_compact hr hr1 ht).exists_bound_of_continuous hq
  refine ⟨B*C, fun g hi hc x => ?_⟩
  rw [kernel_formula hr hr1 ht]
  exact test_bound (hq.comp (continuous_id'.sub continuous_const)) (fun y => hB _) hi hc

set_option maxHeartbeats 450000 in
private lemma mean_close (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (C : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : TW2.Space n → ℝ, Integrable g → (∫ x, |g x|) ≤ C →
      ∀ x y : TW2.Space n, dist x y < δ → |TW2.meanAt r g x t - TW2.meanAt r g y t| < ε := by
  obtain ⟨a,ha,ha'⟩ := exists_pos_mul_lt he C
  have hq := kernel_cont (n := n) r t
  have hk := kernel_compact (n := n) hr hr1 ht
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hq
  obtain ⟨δ,hδ,h⟩ := uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hq) a ha
  refine ⟨δ,hδ,?_⟩
  intro g hi hc x y hxy
  have hcont (u : TW2.Space n) : Continuous (fun z => kernel r t (z-u)) :=
    hq.comp (continuous_id'.sub continuous_const)
  have hInt (u : TW2.Space n) : Integrable (fun z => kernel r t (z-u) * g z) :=
    hi.bdd_mul (hcont u).aestronglyMeasurable (Eventually.of_forall fun z => hB _)
  rw [kernel_formula hr hr1 ht,kernel_formula hr hr1 ht,← integral_sub (hInt x) (hInt y)]
  simp_rw [← sub_mul]
  refine lt_of_le_of_lt (test_bound ((hcont x).sub (hcont y)) (B := a) ?_ hi hc) ?_
  · intro z
    rw [Pi.sub_apply, ← Real.dist_eq]
    exact (h (by rw [dist_sub_left]; exact hxy)).le
  · rwa [mul_comm]

lemma fst_top : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

lemma snd_top : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

/-- Extract a single subsequence for all radii, scales and centers of
a countable dense set. -/
private lemma extract {J : Type*} [Countable J] (a : ℕ → J → ℝ)
    (h : ∀ j, ∃ B : ℝ, ∀ i, |a i j| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, Tendsto (fun z : ℕ × ℕ =>
      |a (φ z.1) j - a (φ z.2) j|) atTop (𝓝 0) := by
  choose B hB using h
  have hc := isCompact_univ_pi (fun j : J => isCompact_Icc (a := -B j) (b := B j))
  obtain ⟨b,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := a)
    (fun i j _ => abs_le.mp (hB j i))
  refine ⟨φ,hφ,fun j => ?_⟩
  have hu := tendsto_pi_nhds.mp ht j
  simpa only [Function.comp_apply,sub_self,abs_zero] using
    ((hu.comp fst_top).sub (hu.comp snd_top)).abs

private lemma point_limit (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    {f : ℕ → X → ℝ} (hi : ∀ i, Integrable (f i)) (hc : ∀ i, (∫ x, |f i x|) ≤ C)
    (hd : ∀ j, Tendsto (fun z : ℕ × ℕ =>
      |TW2.meanAt r (f z.1) (denseSeq X j) t - TW2.meanAt r (f z.2) (denseSeq X j) t|)
        atTop (𝓝 0)) (x : X) :
    Tendsto (fun z : ℕ × ℕ => |TW2.meanAt r (f z.1) x t - TW2.meanAt r (f z.2) x t|)
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun z =>
    h.trans_le (abs_nonneg _),?_⟩
  intro ε he
  have he' : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,h⟩ := mean_close n hr hr1 ht C he'
  obtain ⟨j,hj⟩ := denseRange_iff.mp (denseRange_denseSeq X) x δ hδ
  filter_upwards [(hd j).eventually_lt_const he'] with z hz
  have hx := h _ (hi z.1) (hc z.1) _ _ hj
  have hy := h _ (hi z.2) (hc z.2) _ _ hj
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hx,abs_lt.mp hy,abs_lt.mp hz])

/-- The smoothed functions are Cauchy in L¹ on every ball along this subsequence. -/
lemma compact_means (hr : 0 < r) (hr1 : r ≤ 1) {C : ℕ → ℝ}
    {f : ℕ → ℕ → X → ℝ} (hs : ∀ l i, Continuous (f l i)) (hi : ∀ l i, Integrable (f l i))
    (hc : ∀ l i, (∫ x, |f l i x|) ≤ C l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l m (R : ℝ), Tendsto (fun z : ℕ × ℕ =>
      ∫ x in ball 0 R, |TW2.meanAt r (f l (φ z.1)) x (stepSize m) -
        TW2.meanAt r (f l (φ z.2)) x (stepSize m)|) atTop (𝓝 0) := by
  let a (i : ℕ) (j : ℕ × ℕ × ℕ) := TW2.meanAt r (f j.1 i) (denseSeq X j.2.2) (stepSize j.2.1)
  have ha (j : ℕ × ℕ × ℕ) : ∃ B : ℝ, ∀ i, |a i j| ≤ B := by
    obtain ⟨B,hB⟩ := mean_bound n hr hr1 (stepSize_pos j.2.1) (C j.1)
    exact ⟨B,fun i => hB _ (hi _ i) (hc _ i) _⟩
  obtain ⟨φ,hφ,ht⟩ := extract a ha
  refine ⟨φ,hφ,?_⟩
  intro l m R
  let A (i : ℕ) (x : X) := TW2.meanAt r (f l (φ i)) x (stepSize m)
  have hA (i : ℕ) : IntegrableOn (A i) (ball 0 R) volume :=
    (mean_integrable (hs l (φ i)) r (stepSize m) R).mono_set ball_subset_closedBall
  obtain ⟨B,hB⟩ := mean_bound n hr hr1 (stepSize_pos m) (C l)
  have hb (i : ℕ) (x : X) : |A i x| ≤ B := hB _ (hi _ _) (hc l _) _
  have hd (x : X) : Tendsto (fun z : ℕ × ℕ => |A z.1 x - A z.2 x|) atTop (𝓝 0) :=
    point_limit hr hr1 (stepSize_pos m) (f := fun i => f l (φ i)) (fun i => hi _ _)
      (fun i => hc l _) (fun j => ht (l,m,j)) x
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (ball (0 : X) R)) (l := atTop (α := ℕ × ℕ))
    (F := fun z x => |A z.1 x - A z.2 x|) (f := fun _ => (0:ℝ)) (fun _ => B+B)
    (Eventually.of_forall (fun z => ((hA z.1).sub (hA z.2)).abs.aestronglyMeasurable))
    (Eventually.of_forall fun z => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
    (integrableOn_const measure_ball_lt_top.ne) (Eventually.of_forall hd)
  rw [integral_zero] at hlim
  exact hlim

end Hessian.Reg.Window
