import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Set Topology
namespace Hessian.Descent

/-!
A scalar proof of the descent once the radial and level-set estimates are available.
Use the smooth matrices *before* taking a limit. This variant retains the errors
in the growth argument and avoids weak compactness of a matrix-valued measure.
The radius variable is real, and d = n - j is a positive integer.
-/

/-- On a ball centered at the origin let M, E be the masses of the trace
and the nonnegative spectral error. D bounds the integral of |div B| on
the outer ball. The hypothesis hflux is the radial inequality obtained
by integrating div(Bx) and bounding the two error terms. -/
theorem radialComparison {d : ℕ} (hd : 0 < d) {M E : ℝ → ℝ} {D x R : ℝ}
    (hx : 0 < x) (hxR : x ≤ R) (hD : 0 ≤ D) (hE : 0 ≤ E x)
    (hM' : ∀ r ∈ Icc x R, DifferentiableAt ℝ M r)
    (hE' : ∀ r ∈ Icc x R, DifferentiableAt ℝ E r)
    (hpos : ∀ r ∈ Icc x R, 0 ≤ deriv E r)
    (hflux : ∀ r ∈ Icc x R, (d : ℝ) * M r ≤
        r * deriv M r + d * r * (deriv E r + D)) :
    M x ≤ x ^ d * (M R / R ^ d) + d * (E R + R * D) := by
  let F := fun r : ℝ => M r / r ^ d + (d : ℝ) / x ^ d * (E r + r * D)
  have hdiff : ∀ r ∈ Icc x R, HasDerivAt F
      ((deriv M r * r ^ d - M r * (d * r ^ (d - 1))) / (r ^ d) ^ 2 +
      d / x ^ d * (deriv E r + 1 * D)) r := by
    intro r hr
    have hr0 := lt_of_lt_of_le hx hr.1
    exact ((hM' r hr).hasDerivAt.div (hasDerivAt_pow d r) (by positivity)).add
      (((hE' r hr).hasDerivAt.add ((hasDerivAt_id' r).mul_const D)).const_mul _)
  have mono : MonotoneOn F (Icc x R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x R)
      (fun r hr => (hdiff r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hdiff r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hri
    have hr : r ∈ Icc x R := interior_subset hri
    have hr0 := lt_of_lt_of_le hx hr.1
    rw [(hdiff r hr).deriv, one_mul]
    have hder : 0 ≤ deriv E r + D := add_nonneg (hpos r hr) hD
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (pow_pos hx d)
          (pow_le_pow_left₀ hx.le hr.1 d)) hder))
    have hid : r ^ (d - 1) * r = r ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hprod := mul_le_mul_of_nonneg_right (hflux r hr) (pow_pos hr0 (d - 1)).le
    field_simp
    linarith [congrArg (fun z : ℝ => deriv M r * z) hid,
      congrArg (fun z : ℝ => d * (deriv E r + D) * z) hid]
  have hh := mono (left_mem_Icc.mpr hxR) (right_mem_Icc.mpr hxR) hxR
  have hnonneg : 0 ≤ (d : ℝ) / x ^ d * (E x + x * D) := by positivity
  have hmn : M x / x ^ d ≤ F R :=
    (le_add_of_nonneg_right hnonneg).trans hh
  rw [div_le_iff₀ (pow_pos hx d)] at hmn
  apply hmn.trans_eq
  dsimp [F]
  field_simp

/-- Zero-error consequence of the radial inequality for positive integer d. -/
theorem radialZero {d : ℕ} (hd : 0 < d) {M : ℝ → ℝ}
    (hM : ∀ x > 0, 0 ≤ M x)
    (hM' : ∀ x > 0, DifferentiableAt ℝ M x)
    (hflux : ∀ r > 0, (d : ℝ) * M r ≤ r * deriv M r)
    (hdecay : Tendsto (fun r => M r / r ^ d) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : M x = 0 := by
  have hlim : Tendsto (fun r => x ^ d * (M r / r ^ d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (x ^ d)
  refine le_antisymm (ge_of_tendsto hlim ?_) (hM x hx)
  filter_upwards [eventually_ge_atTop x] with r hr
  have cmp := radialComparison (M := M) (E := fun _ => 0) (D := 0) hd hx hr
    le_rfl le_rfl (fun t ht => hM' t (hx.trans_le ht.1))
    (fun _ _ => differentiableAt_const _) (by simp)
    (fun t ht => by simpa using hflux t (hx.trans_le ht.1))
  simpa using cmp

/-- A pair of integral estimates on the low and high levels.
For p = 2 these are the two squared bounds used in (3.17).
For p = 3 they follow from (2.8), (3.18), and Hölder on bounded
levels, with the stronger bound C/L on the unsquared tail allowing C/L
also for its cube once L ≥ 1. -/
def SplitEstimate (p : ℕ) (f : ℕ → ℝ) (low : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ L ≥ (1 : ℝ), ∀ m : ℕ, ∃ a b : ℝ,
    0 ≤ f m ∧ f m ≤ a + b ∧ a ^ p ≤ C * low L m ∧ b ^ p ≤ C / L

theorem SplitEstimate.vanish {p : ℕ} {f : ℕ → ℝ} {low : ℝ → ℕ → ℝ}
    (h : SplitEstimate p f low) (hlow : ∀ L ≥ (1 : ℝ), Tendsto (low L) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, he⟩ := h
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun m => ha.trans_le (by obtain ⟨_, _, h0, _⟩ := he 1 le_rfl m; exact h0)), ?_⟩
  intro ε hε
  have hp : 0 < (ε/2) ^ p := by positivity
  obtain ⟨L, hL⟩ := exists_gt (max 1 (C / (ε/2) ^ p))
  obtain ⟨hL1, hLC⟩ := max_lt_iff.mp hL
  have htail : C / L < (ε/2) ^ p :=
    (div_lt_iff₀ (by linarith : 0 < L)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hLC)
  have lim : Tendsto (fun m => C * low L m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hlow L hL1.le).const_mul C
  filter_upwards [lim.eventually_lt_const hp] with m hm
  obtain ⟨a, b, _, hsum, ha, hb⟩ := he L hL1.le m
  have ha' := lt_of_pow_lt_pow_left₀ p (half_pos hε).le (ha.trans_lt hm)
  have hb' := lt_of_pow_lt_pow_left₀ p (half_pos hε).le (hb.trans_lt htail)
  linarith

/-- Radial data for one step. M is the integral of the lower energy,
E and D are the spectral and divergence error integrals divided by d.
Thus the trace mass is d M. All displayed inequalities are for smooth
approximants and are meaningful without a limiting measure. -/
structure RadialData (d p : ℕ) (M E D : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ m r, 0 < r → 0 ≤ M m r ∧ 0 ≤ E m r ∧ 0 ≤ D m r
  comparison : ∀ m r R, 0 < r → r ≤ R →
    M m r ≤ r ^ d * (M m R / R ^ d) + d * (E m R + R * D m R)
  growth : ∃ C : ℝ, ∀ m R, 1 ≤ R → M m R ≤ C * R ^ p

theorem RadialData.vanish {d p : ℕ} {M E D : ℕ → ℝ → ℝ}
    (h : RadialData d p M E D) (hp : p < d)
    (herr : ∀ R > 0, Tendsto (fun m => E m R) atTop (𝓝 0) ∧
      Tendsto (fun m => D m R) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : Tendsto (fun m => M m x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun m => ha.trans_le (h.nonneg m x hx).1), ?_⟩
  intro ε hε
  obtain ⟨C, hg⟩ := h.growth
  obtain ⟨R, hR⟩ := exists_gt (max x (max 1 (x ^ d * C / (ε/2))))
  obtain ⟨hxR, hR'⟩ := max_lt_iff.mp hR
  obtain ⟨hR1, hRC⟩ := max_lt_iff.mp hR'
  have hR0 := hx.trans hxR
  have hmain : ∀ m, x ^ d * (M m R / R ^ d) < ε/2 := by
    intro m
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hR0 d)]
    calc
      x ^ d * M m R ≤ x ^ d * (C * R ^ p) :=
        mul_le_mul_of_nonneg_left (hg m R hR1.le) (pow_pos hx d).le
      _ = x ^ d * C * R ^ p := by ring
      _ < R * (ε/2) * R ^ p :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos hε)).mp hRC) (pow_pos hR0 p)
      _ = ε/2 * R ^ (p+1) := by ring
      _ ≤ ε/2 * R ^ d := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR1.le hp) (half_pos hε).le
  obtain ⟨hE, hD⟩ := herr R hR0
  have herror : Tendsto (fun m => (d : ℝ) * (E m R + R * D m R)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hE.add (hD.const_mul R)).const_mul (d : ℝ)
  filter_upwards [herror.eventually_lt_const (half_pos hε)] with m hm
  have hcmp := h.comparison m x R hx hxR.le
  linarith [hmain m]


open MeasureTheory

/-- (3.15) for locally finite measures. The hypothesis hupper is the
compact-set upper bound from local weak convergence. Z decreases to
minus infinity almost everywhere for the *limiting measure*, whose
support may be dense. The sets in the conclusion move with m. -/
theorem boundedLevels {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {ν : ℕ → Measure X} [∀ m, IsFiniteMeasureOnCompacts (ν m)]
    {Z : ℕ → X → ℝ}
    (hupper : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, μ.real K < ε →
      ∀ᶠ m in atTop, (ν m).real K < ε)
    (hcont : ∀ m, Continuous (Z m)) (hdecr : Antitone Z)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => Z m x) atTop atBot)
    {K : Set X} (hK : IsCompact K) (L : ℝ)
    {low : ℕ → ℝ} (hdom : ∀ m, 0 ≤ low m ∧
      2 * low m ≤ (ν m).real (K ∩ {x | -L ≤ Z m x})) :
    Tendsto low atTop (𝓝 0) := by
  let S := fun i : ℕ => K ∩ {x | -L ≤ Z i x}
  have hc : ∀ i, IsCompact (S i) := fun i =>
    hK.inter_right (isClosed_le continuous_const (hcont i))
  have ha : Antitone S := fun _ _ hij x hx => ⟨hx.1, hx.2.trans (hdecr hij x)⟩
  have hz : μ (⋂ i, S i) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hpoles)
    intro x hx hp
    obtain ⟨i, hi⟩ := (hp.eventually (eventually_lt_atBot (-L))).exists
    exact (not_lt_of_ge (mem_iInter.mp hx i).2) hi
  have hl := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hc i).measurableSet.nullMeasurableSet) ha ⟨0, (hc 0).measure_lt_top.ne⟩
  rw [hz] at hl
  have hreal : Tendsto (fun i => μ.real (S i)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  refine tendsto_order.mpr ⟨fun a h => Eventually.of_forall
    (fun m => h.trans_le (hdom m).1), ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := (hreal.eventually_lt_const hε).exists
  filter_upwards [eventually_ge_atTop i, hupper (S i) (hc i) ε hi] with m hm hm'
  calc
    low m ≤ 2 * low m := by linarith [(hdom m).1]
    _ ≤ (ν m).real (S m) := (hdom m).2
    _ ≤ (ν m).real (S i) := measureReal_mono (ha hm) (hc i).measure_lt_top.ne
    _ < ε := hm'

/-- The full scalar downward induction. M j m R is the mass of the
energy of order j for approximant m on the ball of radius R. The input
at the top order consists only of decay on each bounded level.
The conclusion at every strictly lower order is decay on the full ball. -/
theorem descent {k n : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (M : ℕ → ℕ → ℝ → ℝ) (low : ℕ → ℝ → ℝ → ℕ → ℝ)
    (htop : ∀ R > 0, ∀ L ≥ (1 : ℝ), Tendsto (low (k-1) R L) atTop (𝓝 0))
    (hsub : ∀ i < k-1, ∀ R > 0, ∀ L ≥ (1 : ℝ), ∀ m, 0 ≤ low i R L m ∧
       low i R L m ≤ M i m R)
    (hstep : ∀ i < k-1, ∃ E D : ℕ → ℝ → ℝ,
      RadialData (n-(i+1)) (n-2*(i+1)) (M i) E D ∧
      ∀ R > 0, SplitEstimate 3 (fun m => E m R) (low (i+1) R) ∧
               SplitEstimate 2 (fun m => D m R) (low (i+1) R)) :
    ∀ i < k-1, ∀ R > 0, Tendsto (fun m => M i m R) atTop (𝓝 0) := by
  intro i hi
  refine Nat.decreasingInduction (n := k-1) (m := i)
    (motive := fun j _ => j < k-1 → ∀ R > 0, Tendsto (fun m => M j m R) atTop (𝓝 0))
    ?_ (fun h => (Nat.lt_irrefl _ h).elim) hi.le hi
  intro j hj ih _ x hx
  have hl : ∀ R > 0, ∀ L ≥ (1 : ℝ), Tendsto (low (j+1) R L) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt
    · change j + 1 = k - 1 at heq
      rw [heq]
      exact htop
    · intro R hR L hL
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ih hlt R hR)
        (fun m => (hsub _ hlt R hR L hL m).1) (fun m => (hsub _ hlt R hR L hL m).2)
  obtain ⟨E, D, data, split⟩ := hstep j hj
  exact data.vanish (by omega) (fun R hR => ⟨(split R hR).1.vanish (hl R hR),
    (split R hR).2.vanish (hl R hR)⟩) hx


/-- A form of Young's inequality avoiding roots. -/
theorem pointwiseYoung {a b f t : ℝ} {q : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hf : f ^ (q+1) ≤ a * b ^ q) :
    t ^ q * f ≤ a + t ^ (q+1) * b := by
  rcases le_or_gt f (t*b) with h|h
  · calc
      t ^ q * f ≤ t ^ q * (t*b) := mul_le_mul_of_nonneg_left h (pow_nonneg ht _)
      _ = t ^ (q+1) * b := by rw [pow_succ, mul_assoc]
      _ ≤ _ := le_add_of_nonneg_left ha
  · have hf0 := (mul_nonneg ht hb).trans_lt h
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht (q+1)) hb))
    apply le_of_mul_le_mul_left _ (pow_pos hf0 q)
    calc
      f ^ q * (t ^ q * f) = t ^ q * f ^ (q+1) := by rw [pow_succ]; ring
      _ ≤ t ^ q * (a * b ^ q) := mul_le_mul_of_nonneg_left hf (pow_nonneg ht q)
      _ = (t*b) ^ q * a := by rw [mul_pow]; ring
      _ ≤ f ^ q * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ht hb) h.le q) ha

/-- An integral form of the product estimate. It applies both to the
divergence (q = 1) and to the spectral defect (q = 2). The numerical
constant is immaterial. -/
theorem integralProduct {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b f : X → ℝ} {C : ℝ} {q : ℕ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hf : Integrable f μ)
    (ha0 : 0 ≤ᵐ[μ] a) (hb0 : 0 ≤ᵐ[μ] b) (hf0 : 0 ≤ᵐ[μ] f)
    (hC : 0 < C) (hB : (∫ x, b x ∂μ) ≤ C)
    (hprod : ∀ᵐ x ∂μ, f x ^ (q+1) ≤ a x * b x ^ q) :
    (∫ x, f x ∂μ) ^ (q+1) ≤ 2 * (2*C) ^ q * ∫ x, a x ∂μ := by
  let Y := ∫ x, f x ∂μ
  have hY : 0 ≤ Y := integral_nonneg_of_ae hf0
  let t := Y / (2*C)
  have ht : 0 ≤ t := by unfold t; positivity
  have hint := integral_mono_ae (hf.const_mul (t ^ q)) (ha.add (hb.const_mul (t ^ (q+1))))
    (by
      filter_upwards [ha0, hb0, hprod] with x hx hy hz
      exact pointwiseYoung hx hy ht hz)
  simp only [integral_const_mul, integral_add ha (hb.const_mul _), Pi.add_apply] at hint
  have hid : t * (2*C) = Y := div_mul_cancel₀ _ (by positivity)
  have hmain : t ^ q * Y ≤ 2 * ∫ x, a x ∂μ := by
    have hbound := mul_le_mul_of_nonneg_left hB (pow_nonneg ht (q+1))
    have heq : t ^ (q+1) * C * 2 = t ^ q * Y := by rw [pow_succ, ← hid]; ring
    change t ^ q * Y ≤ _ at hint
    linarith
  calc
    _ = (2*C) ^ q * (t ^ q * Y) := by
      change Y ^ (q+1) = _
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (2*C), hid]
    _ ≤ (2*C) ^ q * (2 * ∫ x, a x ∂μ) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring


/-- S L m is the set of points on bounded levels. Here a is the
energy, f the normalized error, and b an auxiliary integrable majorant.
Constants (including the lower bound for |Z| on a compact set) are
absorbed into b. For the estimate before (3.17), use q = 1 and b proportional to σ_j.
For (2.8), use q = 2 and b proportional to |p|²(σ_{j-2}+σ_{j-1}).
The hypotheses then require only one power of L on high levels. -/
def ProductBound {X : Type*} [MeasurableSpace X] (q : ℕ) (μ : Measure X)
    (S : ℝ → ℕ → Set X) (a f : ℕ → X → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m, ∃ b : X → ℝ,
    Integrable (a m) μ ∧ Integrable b μ ∧ Integrable (f m) μ ∧
    0 ≤ᵐ[μ] a m ∧ 0 ≤ᵐ[μ] b ∧ 0 ≤ᵐ[μ] f m ∧
    (∫ x, a m x ∂μ) ≤ C ∧ (∫ x, b x ∂μ) ≤ C ∧
    (∀ᵐ x ∂μ, f m x ^ (q+1) ≤ a m x * b x ^ q) ∧
    ∀ L ≥ (1 : ℝ), ∀ᵐ x ∂μ, x ∉ S L m → L * f m x ^ (q+1) ≤ a m x * b x ^ q

theorem ProductBound.split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℕ} {S : ℝ → ℕ → Set X} {a f : ℕ → X → ℝ}
    (h : ProductBound q μ S a f) (hs : ∀ L m, MeasurableSet (S L m)) :
    SplitEstimate (q+1) (fun m => ∫ x, f m x ∂μ)
      (fun L m => ∫ x in S L m, a m x ∂μ) := by
  obtain ⟨C, hC, he⟩ := h
  have hC0 : 0 < C := by linarith
  let c := 2 * (2*C) ^ q
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*C, ?_⟩
  intro L hL m
  have hL0 : 0 < L := by linarith
  obtain ⟨b, ha, hb, hf, ha0, hb0, hf0, hA, hB, hprod, htail⟩ := he m
  let T := S L m
  refine ⟨∫ x in T, f m x ∂μ, ∫ x in Tᶜ, f m x ∂μ, integral_nonneg_of_ae hf0,
    (integral_add_compl (hs L m) hf).ge, ?_, ?_⟩
  · have hlow := integralProduct (μ := μ.restrict T)
      ha.integrableOn hb.integrableOn hf.integrableOn
      (ae_restrict_of_ae ha0) (ae_restrict_of_ae hb0) (ae_restrict_of_ae hf0) hC0
      ((setIntegral_le_integral hb hb0).trans hB) (ae_restrict_of_ae hprod)
    exact hlow.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hC)
        (integral_nonneg_of_ae (ae_restrict_of_ae ha0)))
  · have hprod' : ∀ᵐ x ∂μ.restrict Tᶜ, f m x ^ (q+1) ≤ (L⁻¹ * a m x) * b x ^ q := by
      apply (ae_restrict_iff' (hs L m).compl).mpr
      filter_upwards [htail L hL] with x hx
      intro hx'
      rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hL0, mul_comm]
      exact hx hx'
    have ht := integralProduct (μ := μ.restrict Tᶜ)
      (ha.const_mul L⁻¹).integrableOn hb.integrableOn hf.integrableOn
      (ae_restrict_of_ae (ha0.mono (fun x hx => mul_nonneg (inv_nonneg.mpr hL0.le) hx)))
      (ae_restrict_of_ae hb0) (ae_restrict_of_ae hf0) hC0
      ((setIntegral_le_integral hb hb0).trans hB) hprod'
    rw [integral_const_mul] at ht
    apply ht.trans
    calc
      c * (L⁻¹ * ∫ x in Tᶜ, a m x ∂μ) ≤ c * (L⁻¹ * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral ha ha0).trans hA) (inv_nonneg.mpr hL0.le)) hc
      _ = c*C / L := by rw [div_eq_inv_mul]; ring


/-- The radial integral of a sequence of densities. In the application
V is Lebesgue measure, and K gives the closed balls. -/
noncomputable def mass {X : Type*} [MeasurableSpace X] (V : Measure X)
    (K : ℝ → Set X) (a : ℕ → X → ℝ) (m : ℕ) (R : ℝ) : ℝ :=
  ∫ x in K R, a m x ∂V

/-- The integral descent from the top-order measure domination to
vanishing of the entire order-zero energy. The analytic hypotheses
still needed from the Hessian theory are explicit. In particular, the
two-ball estimate and both product bounds must refer to the same
sequence, along with the mass growth bound (3.20). The index i here
is j - 1 in the paper; e and g are divided by n - j. -/
theorem integralDescent {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {ν : ℕ → Measure X} [∀ m, IsFiniteMeasureOnCompacts (ν m)]
    (V : Measure X) (K : ℝ → Set X) (a : ℕ → ℕ → X → ℝ)
    (Z : ℕ → X → ℝ)
    (hK : ∀ R > 0, IsCompact (K R))
    (hupper : ∀ S : Set X, IsCompact S → ∀ ε : ℝ, μ.real S < ε →
      ∀ᶠ m in atTop, (ν m).real S < ε)
    (hcont : ∀ m, Continuous (Z m)) (hdecr : Antitone Z)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => Z m x) atTop atBot)
    (henergy : ∀ i < k, ∀ m R, 0 < R →
        IntegrableOn (a i m) (K R) V ∧ 0 ≤ᵐ[V.restrict (K R)] a i m)
    (hdom : ∀ m, ∀ S : Set X, IsCompact S →
        2 * (∫ x in S, a (k-1) m x ∂V) ≤ (ν m).real S)
    (hstep : ∀ i < k-1, ∃ e g : ℕ → X → ℝ,
      RadialData (n-(i+1)) (n-2*(i+1)) (mass V K (a i)) (mass V K e) (mass V K g) ∧
      ∀ R > 0,
        ProductBound 2 (V.restrict (K R)) (fun L m => {x | -L ≤ Z m x}) (a (i+1)) e ∧
        ProductBound 1 (V.restrict (K R)) (fun L m => {x | -L ≤ Z m x}) (a (i+1)) g) :
    ∀ R > 0, Tendsto (fun m => ∫ x in K R, a 0 m x ∂V) atTop (𝓝 0) := by
  let S := fun (L : ℝ) m => {x | -L ≤ Z m x}
  have hS : ∀ L m, IsClosed (S L m) := fun _ m => isClosed_le continuous_const (hcont m)
  let low := fun i R L m => ∫ x in S L m, a i m x ∂V.restrict (K R)
  refine descent hk hn (fun i => mass V K (a i)) low ?_ ?_ ?_ 0 (by omega)
  · intro R hR L _
    apply boundedLevels hupper hcont hdecr hpoles (hK R hR) L
    intro m
    refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae
      (henergy (k-1) (by omega) m R hR).2), ?_⟩
    unfold low
    rw [Measure.restrict_restrict (hS L m).measurableSet, inter_comm]
    exact hdom m _ ((hK R hR).inter_right (hS L m))
  · intro i hi R hR L _ m
    obtain ⟨ha, ha0⟩ := henergy i (by omega) m R hR
    exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae ha0), setIntegral_le_integral ha ha0⟩
  · intro i hi
    obtain ⟨e, g, radial, prod⟩ := hstep i hi
    refine ⟨mass V K e, mass V K g, radial, ?_⟩
    intro R hR
    have hm := fun L m => (hS L m).measurableSet
    exact ⟨(prod R hR).1.split hm, (prod R hR).2.split hm⟩


section Constancy

open Metric
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Integrate the derivative on the segment from x to h + x. -/
theorem segmentBound {f : X → ℝ} (hf : ContDiff ℝ 1 f) (x h : X) :
    ‖f (h+x) - f x‖ ≤ ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ f (t • h + x)‖ * ‖h‖ := by
  let γ := fun t : ℝ => t • h + x
  have hγ : Continuous γ := (continuous_id.smul continuous_const).add continuous_const
  have hd : ∀ t : ℝ, HasDerivAt γ h t := fun t => by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const h).add_const x)
  have hc := (hf.continuous_fderiv one_ne_zero).comp hγ
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := f ∘ γ) (f' := fun t => fderiv ℝ f (γ t) h)
    (fun t _ => ((hf.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t)))
    ((hc.clm_apply (continuous_const (y := h))).intervalIntegrable _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := 0) (b := 1) (f := fun t => fderiv ℝ f (γ t) h) (g := fun t => ‖fderiv ℝ f (γ t)‖ * ‖h‖)
    zero_le_one (Eventually.of_forall (fun t _ => (fderiv ℝ f (γ t)).le_opNorm h))
    ((hc.norm.mul continuous_const).intervalIntegrable _ _)
  rw [heq, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hle
  simpa only [Function.comp_apply, γ, one_smul, zero_smul, zero_add] using hle

variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {V : Measure X} [IsLocallyFiniteMeasure V] [V.IsAddLeftInvariant] [SFinite V]

omit [SFinite V] in
theorem shiftedBall {f : X → ℝ} (hc : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (h : X) (R t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in closedBall 0 R, f (t • h + x) ∂V) ≤
      ∫ y in closedBall 0 (R + ‖h‖ + 1), f y ∂V := by
  let σ := fun x : X => t • h + x
  let T := closedBall (0 : X) (R + ‖h‖ + 1)
  have hσ : Continuous σ := continuous_const.add continuous_id
  have hsub : closedBall (0 : X) R ⊆ σ ⁻¹' T := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    change t • h + x ∈ closedBall 0 (R + ‖h‖ + 1)
    rw [mem_closedBall, dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg h]
  have hcomp : IsCompact (σ ⁻¹' T) := by
    have hid : σ ⁻¹' T = closedBall (-(t • h)) (R + ‖h‖ + 1) := by
      ext x
      simp only [mem_preimage, σ, T, mem_closedBall, sub_zero, dist_eq_norm_sub,
        sub_neg_eq_add, add_comm x]
    rw [hid]
    exact isCompact_closedBall _ _
  refine le_trans (setIntegral_mono_set ((hc.comp hσ).continuousOn.integrableOn_compact
      (μ := V) hcomp) (Eventually.of_forall (fun x => hpos _)) (Eventually.of_forall hsub)) ?_
  exact ((measurePreserving_add_left V (t • h)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft _).measurableEmbedding f T).le

/-- The L¹ difference under translation is controlled by the local L¹
norm of the gradient. The extra 1 makes the outer radius positive at R = 0. -/
theorem translationBound {f : X → ℝ} (hf : ContDiff ℝ 1 f) (h : X) (R : ℝ) :
    (∫ x in closedBall 0 R, ‖f (h+x) - f x‖ ∂V) ≤
      (∫ x in closedBall 0 (R + ‖h‖ + 1), ‖fderiv ℝ f x‖ ∂V) * ‖h‖ := by
  let g := fun (x : X) (t : ℝ) => ‖fderiv ℝ f (t • h + x)‖ * ‖h‖
  have cg : Continuous (Function.uncurry g) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      ((continuous_snd.smul continuous_const).add continuous_fst)).norm.mul continuous_const
  have ig : Integrable (Function.uncurry g)
      ((V.restrict (closedBall 0 R)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact cg.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
  have cF : Continuous (fun x : X => ‖f (h+x) - f x‖) :=
    ((hf.continuous.comp (continuous_const.add continuous_id)).sub hf.continuous).norm
  apply (integral_mono (cF.continuousOn.integrableOn_compact
    (μ := V) (isCompact_closedBall 0 R)) ig.integral_prod_left
    (fun x => segmentBound hf x h)).trans
  apply (integral_integral_swap ig).le.trans
  let C := (∫ x in closedBall 0 (R + ‖h‖ + 1), ‖fderiv ℝ f x‖ ∂V) * ‖h‖
  have eqC : (∫ _ in Icc (0:ℝ) 1, C) = C := by
    rw [setIntegral_const, Real.volume_real_Icc]
    simp
  apply le_trans _ eqC.le
  refine integral_mono_ae ig.integral_prod_right (integrableOn_const (by simp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change (∫ x in closedBall 0 R, ‖fderiv ℝ f (t • h + x)‖ * ‖h‖ ∂V) ≤ C
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (shiftedBall (V := V)
    (hf.continuous_fderiv one_ne_zero).norm (fun x => norm_nonneg _) h R t ht) (norm_nonneg _)


/-- A local L¹ gradient limit forces translation invariance. -/
theorem translationInvariant {r : X → ℝ} {u : ℕ → X → ℝ}
    (hr : Measurable r) (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hb : ∀ m x, ‖u m x‖ ≤ 1)
    (hl : ∀ᵐ x ∂V, Tendsto (fun m => u m x) atTop (𝓝 (r x)))
    (hg : ∀ R > 0, Tendsto (fun m => ∫ x in closedBall 0 R,
      ‖fderiv ℝ (u m) x‖ ∂V) atTop (𝓝 0))
    (h : X) : ∀ᵐ x ∂V, r (h+x) = r x := by
  let g := fun x => ‖r (h+x) - r x‖
  let F := fun m x => ‖u m (h+x) - u m x‖
  have hshift : ∀ᵐ x ∂V, Tendsto (fun m => u m (h+x)) atTop (𝓝 (r (h+x))) := by
    have ht := hl
    rw [← map_add_left_ae V h] at ht
    exact eventually_map.mp ht
  have hlim : ∀ᵐ x ∂V, Tendsto (fun m => F m x) atTop (𝓝 (g x)) := by
    filter_upwards [hshift, hl] with x hs hx
    exact (hs.sub hx).norm
  have hmeas : Measurable g := ((hr.comp (measurable_const.add measurable_id)).sub hr).norm
  have hcont : ∀ m, Continuous (F m) := fun m =>
    (((hu m).continuous.comp (continuous_const.add continuous_id)).sub (hu m).continuous).norm
  have hb' : ∀ m x, ‖F m x‖ ≤ 2 := by
    intro m x
    unfold F
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb m (h+x), hb m x])
  suffices hball : ∀ n : ℕ, ∀ᵐ x ∂V.restrict (closedBall 0 (n : ℝ)), r (h+x) = r x by
    have hall := (ae_restrict_iUnion_iff (fun n : ℕ => closedBall (0 : X) (n : ℝ))
      (fun x => r (h+x) = r x)).mpr hball
    rwa [iUnion_closedBall_nat, Measure.restrict_univ] at hall
  intro n
  let K := closedBall (0 : X) (n : ℝ)
  have hI : Integrable (fun _ : X => (2 : ℝ)) (V.restrict K) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hgb : Integrable g (V.restrict K) :=
    hI.mono' hmeas.aestronglyMeasurable (ae_restrict_of_ae
      (hlim.mono fun x hx => le_of_tendsto hx.norm (Eventually.of_forall (fun m => hb' m x))))
  have hT := tendsto_integral_of_dominated_convergence
    (F := F) (f := g) (fun _ => 2) (fun m => (hcont m).aestronglyMeasurable)
    hI (fun m => Eventually.of_forall (hb' m)) (ae_restrict_of_ae hlim)
  have hgT := (hg (n + ‖h‖ + 1) (by positivity)).mul_const ‖h‖
  have hle := le_of_tendsto_of_tendsto' hT hgT
    (fun m => translationBound (V := V) (hu m) h (n : ℝ))
  rw [zero_mul] at hle
  have hpos : 0 ≤ g := fun x => norm_nonneg _
  have heq := (integral_eq_zero_iff_of_nonneg hpos hgb).mp
    (le_antisymm hle (integral_nonneg hpos))
  exact heq.mono fun x hx => sub_eq_zero.mp (norm_eq_zero.mp hx)

omit [ProperSpace X] [IsLocallyFiniteMeasure V] [NormedSpace ℝ X] in
/-- A measurable function invariant under each translation a.e.
is a.e. constant. The exceptional set is allowed to depend on h. -/
theorem constantOfTranslations [NeZero V] {r : X → ℝ} (hr : Measurable r)
    (ht : ∀ h, ∀ᵐ x ∂V, r (h+x) = r x) : ∃ c : ℝ, ∀ᵐ x ∂V, r x = c := by
  have hmeas : MeasurableSet {p : X × X | r (p.1+p.2) = r p.2} :=
    measurableSet_eq_fun (hr.comp (measurable_fst.add measurable_snd)) (hr.comp measurable_snd)
  have hswap : ∀ᵐ x ∂V, ∀ᵐ h ∂V, r (h+x) = r x :=
    (Measure.ae_ae_comm (p := fun h x => r (h+x) = r x) hmeas).mp
      (Eventually.of_forall ht)
  obtain ⟨x, hx⟩ := hswap.exists
  refine ⟨r x, ?_⟩
  rw [← map_add_left_ae V x, eventually_map]
  exact hx.mono fun y hy => by simpa only [add_comm y] using hy


omit [V.IsAddLeftInvariant] [SFinite V] in
/-- At order zero, a local lower bound on |Z| gives the estimate of
the squared gradient by the energy assumed in hgrad. -/
theorem gradientDecay {u : ℕ → X → ℝ} {a : ℕ → X → ℝ}
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (ha : ∀ m R, 0 < R → IntegrableOn (a m) (closedBall 0 R) V ∧
      0 ≤ᵐ[V.restrict (closedBall 0 R)] a m)
    (hgrad : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ m, ∀ᵐ x ∂V.restrict (closedBall 0 R),
      ‖fderiv ℝ (u m) x‖ ^ 2 ≤ a m x * C)
    (hdec : ∀ R > 0, Tendsto (fun m => ∫ x in closedBall 0 R, a m x ∂V) atTop (𝓝 0)) :
    ∀ R > 0, Tendsto (fun m => ∫ x in closedBall 0 R,
      ‖fderiv ℝ (u m) x‖ ∂V) atTop (𝓝 0) := by
  intro R hR
  obtain ⟨C, hC, hp⟩ := hgrad R hR
  let K := closedBall (0 : X) R
  let B := max 1 (∫ _ in K, C ∂V)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hI : Integrable (fun _ : X => C) (V.restrict K) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hnn (m : ℕ) : 0 ≤ ∫ x in K, ‖fderiv ℝ (u m) x‖ ∂V :=
    integral_nonneg fun _ => norm_nonneg _
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun m => hb.trans_le (hnn m)), ?_⟩
  intro ε hε
  have hlim := (hdec R hR).const_mul (2 * (2*B)^1)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (pow_pos hε 2)] with m hm
  have he := integralProduct (q := 1) (f := fun x => ‖fderiv ℝ (u m) x‖)
    (ha m R hR).1 hI
    (((hu m).continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (ha m R hR).2 (Eventually.of_forall (fun _ => hC.le))
      (Eventually.of_forall (fun _ => norm_nonneg _)) hB (le_max_right _ _)
      (by simpa only [pow_one] using hp m)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (he.trans_lt hm)

/-- For a sequence of quotients u in [0,1] with vanishing order-zero
energy, its a.e. limit r is constant. -/
theorem constantRatio [NeZero V] {u : ℕ → X → ℝ} {a : ℕ → X → ℝ} {r : X → ℝ}
    (hr : Measurable r) (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hb : ∀ m x, ‖u m x‖ ≤ 1)
    (hl : ∀ᵐ x ∂V, Tendsto (fun m => u m x) atTop (𝓝 (r x)))
    (ha : ∀ m R, 0 < R → IntegrableOn (a m) (closedBall 0 R) V ∧
      0 ≤ᵐ[V.restrict (closedBall 0 R)] a m)
    (hgrad : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ m, ∀ᵐ x ∂V.restrict (closedBall 0 R),
      ‖fderiv ℝ (u m) x‖ ^ 2 ≤ a m x * C)
    (hdec : ∀ R > 0, Tendsto (fun m => ∫ x in closedBall 0 R, a m x ∂V) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂V, r x = c :=
  constantOfTranslations hr (translationInvariant hr hu hb hl (gradientDecay hu ha hgrad hdec))


/-- The last step of Lemma 3.1 for real representatives of the limits
off their null pole sets. Assume that the order-zero energy dominates
|Z| times the square of the gradient of the quotient. -/
theorem proportionalOfEnergy [NeZero V] {u v a : ℕ → X → ℝ} {U W : X → ℝ}
    (hU : Measurable U) (hW : Measurable W)
    (hs : ∀ m, ContDiff ℝ 1 (u m) ∧ ContDiff ℝ 1 (v m))
    (hneg : ∀ m x, u m x < 0 ∧ v m x < 0)
    (hanti : Antitone (fun m x => u m x + v m x))
    (hl : ∀ᵐ x ∂V, U x < 0 ∧ W x < 0 ∧
      Tendsto (fun m => u m x) atTop (𝓝 (U x)) ∧
      Tendsto (fun m => v m x) atTop (𝓝 (W x)))
    (ha : ∀ m R, 0 < R → IntegrableOn (a m) (closedBall 0 R) V ∧
      0 ≤ᵐ[V.restrict (closedBall 0 R)] a m)
    (hzero : ∀ m x, |u m x + v m x| *
      ‖fderiv ℝ (fun y => u m y / (u m y + v m y)) x‖ ^ 2 ≤ a m x)
    (hdec : ∀ R > 0, Tendsto (fun m => ∫ x in closedBall 0 R, a m x ∂V) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂V, U x = c * W x := by
  let z := fun m x => u m x + v m x
  let r := fun m x => u m x / z m x
  have hz : ∀ m x, z m x < 0 := fun m x => add_neg (hneg m x).1 (hneg m x).2
  have hzs : ∀ m, ContDiff ℝ 1 (z m) := fun m => (hs m).1.add (hs m).2
  have hrs : ∀ m, ContDiff ℝ 1 (r m) := fun m =>
    (hs m).1.div (hzs m) (fun x => (hz m x).ne)
  have hrb : ∀ m x, ‖r m x‖ ≤ 1 := by
    intro m x
    unfold r
    rw [Real.norm_eq_abs, abs_of_pos (div_pos_of_neg_of_neg (hneg m x).1 (hz m x)),
      div_le_iff_of_neg (hz m x), one_mul]
    exact add_le_of_nonpos_right (hneg m x).2.le
  have hrl : ∀ᵐ x ∂V, Tendsto (fun m => r m x) atTop (𝓝 (U x / (U x + W x))) := by
    filter_upwards [hl] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact h3.div (h3.add h4) (add_neg h1 h2).ne
  have hgrad : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ m, ∀ᵐ x ∂V.restrict (closedBall 0 R),
      ‖fderiv ℝ (r m) x‖ ^ 2 ≤ a m x * C := by
    intro R hR
    obtain ⟨y, _, hmax⟩ := (isCompact_closedBall (0 : X) R).exists_isMaxOn
      (nonempty_closedBall.mpr hR.le) (hzs 0).continuous.continuousOn
    refine ⟨(-z 0 y)⁻¹, inv_pos.mpr (neg_pos.mpr (hz 0 y)), ?_⟩
    intro m
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [← div_eq_mul_inv, le_div_iff₀ (neg_pos.mpr (hz 0 y)), mul_comm]
    have hzx : z m x ≤ z 0 y := (hanti (Nat.zero_le m) x).trans (hmax hx)
    have hle : -z 0 y ≤ |z m x| := by rw [abs_of_neg (hz m x)]; exact neg_le_neg hzx
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hzero m x)
  obtain ⟨b, hb⟩ := constantRatio (r := fun x => U x / (U x + W x))
    (hU.div (hU.add hW)) hrs hrb hrl ha hgrad hdec
  obtain ⟨x, ⟨hx, hy, _⟩, hx'⟩ := (hl.and hb).exists
  have hb0 : 0 < b := hx' ▸ div_pos_of_neg_of_neg hx (add_neg hx hy)
  have hb1 : b < 1 := by
    rw [← hx', div_lt_iff_of_neg (add_neg hx hy), one_mul]
    exact add_lt_of_neg_right _ hy
  refine ⟨b / (1-b), div_pos hb0 (sub_pos.mpr hb1), ?_⟩
  filter_upwards [hl, hb] with y hy' hby
  have hid := (div_eq_iff (add_neg hy'.1 hy'.2.1).ne).mp hby
  rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr hb1).ne']
  linarith


/-- A conditional integral version of Lemma 3.1. The approximants u and v
are real, and U,W are representatives of the limits defined V-a.e.
The measure μ carries the poles and V is the underlying volume measure.
The hypotheses concern domination, growth, and differential/product
inequalities on the smooth approximants. This theorem does not construct
the approximants or identify or estimate a Hessian measure. -/
theorem proportional [NeZero V] {k n : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {ν : ℕ → Measure X} [∀ m, IsFiniteMeasureOnCompacts (ν m)]
    {u v : ℕ → X → ℝ} {U W : X → ℝ} (a : ℕ → ℕ → X → ℝ)
    (hU : Measurable U) (hW : Measurable W)
    (hs : ∀ m, ContDiff ℝ 1 (u m) ∧ ContDiff ℝ 1 (v m))
    (hneg : ∀ m x, u m x < 0 ∧ v m x < 0)
    (hanti : Antitone (fun m x => u m x + v m x))
    (hl : ∀ᵐ x ∂V, U x < 0 ∧ W x < 0 ∧
      Tendsto (fun m => u m x) atTop (𝓝 (U x)) ∧
      Tendsto (fun m => v m x) atTop (𝓝 (W x)))
    (hupper : ∀ S : Set X, IsCompact S → ∀ ε : ℝ, μ.real S < ε →
      ∀ᶠ m in atTop, (ν m).real S < ε)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => u m x + v m x) atTop atBot)
    (henergy : ∀ i < k, ∀ m R, 0 < R →
        IntegrableOn (a i m) (closedBall 0 R) V ∧ 0 ≤ᵐ[V.restrict (closedBall 0 R)] a i m)
    (hdom : ∀ m, ∀ S : Set X, IsCompact S →
        2 * (∫ x in S, a (k-1) m x ∂V) ≤ (ν m).real S)
    (hstep : ∀ i < k-1, ∃ e g : ℕ → X → ℝ,
      RadialData (n-(i+1)) (n-2*(i+1)) (mass V (closedBall 0) (a i))
        (mass V (closedBall 0) e) (mass V (closedBall 0) g) ∧
      ∀ R > 0, let S := fun (L : ℝ) m => {x | -L ≤ u m x + v m x}
        ProductBound 2 (V.restrict (closedBall 0 R)) S (a (i+1)) e ∧
        ProductBound 1 (V.restrict (closedBall 0 R)) S (a (i+1)) g)
    (hzero : ∀ m x, |u m x + v m x| *
      ‖fderiv ℝ (fun y => u m y / (u m y + v m y)) x‖ ^ 2 ≤ a 0 m x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂V, U x = c * W x := by
  apply proportionalOfEnergy hU hW hs hneg hanti hl (henergy 0 (by omega)) hzero
  exact integralDescent hk hn V (closedBall 0) a (fun m x => u m x + v m x)
    (fun _ _ => isCompact_closedBall _ _) hupper
    (fun m => (hs m).1.continuous.add (hs m).2.continuous)
    hanti hpoles henergy hdom hstep

end Constancy
end Hessian.Descent
