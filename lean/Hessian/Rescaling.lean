import Hessian.Rigidity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hessian.Rescaling

/-! Scalar and local integral steps of Section 4. A multiplier sequence can be
chosen rational, but only its real values strictly below one are used here. -/

/-- The exceptional multiplier is eventually avoided even when the limiting
fraction is one half and the exceptional multiplier itself is one. -/
theorem avoid_tie {t : ℕ → ℝ} (θ : ℝ) (ht : ∀ i, t i ∈ Set.Ioo (0:ℝ) 1)
    (hlim : Tendsto t atTop (𝓝 1)) :
    ∀ᶠ i in atTop, θ ≠ t i * (1 - θ) := by
  by_cases h : (1:ℝ) * (1 - θ) = θ
  · filter_upwards with i
    have hi := (ht i).2
    intro he
    nlinarith
  · filter_upwards [(hlim.mul_const (1 - θ)).eventually_ne h] with i hi
    exact Ne.symm hi

/-- Separation of the translated branches of the maximum. -/
theorem separation {m n : ℕ → ℝ} {θ r : ℝ}
    (hs : Tendsto (fun j => m j + n j) atTop atTop)
    (hq : Tendsto (fun j => m j / (m j + n j)) atTop (𝓝 θ))
    (hne : θ ≠ r * (1 - θ)) :
    Tendsto (fun j => m j - r * n j) atTop atTop ∨
    Tendsto (fun j => m j - r * n j) atTop atBot := by
  have he : (fun j => (m j + n j) * (m j / (m j + n j) -
        r * (1 - m j / (m j + n j)))) =ᶠ[atTop] (fun j => m j - r * n j) := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with j hj
    have h : m j + n j ≠ 0 := ne_of_gt hj
    field_simp
    ring
  have hv := hq.sub ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hq).const_mul r)
  rcases hne.lt_or_gt with h | h
  · exact .inr ((hs.atTop_mul_neg (sub_neg.mpr h) hv).congr' he)
  · exact .inl ((hs.atTop_mul_pos (sub_pos.mpr h) hv).congr' he)

/-- Inputs from weak convergence of the rescaled measures. B is the integral
of a nonnegative test function against the nonzero tangent, or its mass on a
bounded subset of the complement of the common pole set in the first case.
The PDE statements providing these inputs are separate obligations. -/
inductive TangentData (k : ℕ) (t f : ℕ → ℝ) (a b : ℝ) : Prop where
  | away (B : ℝ) (pos : 0 < B)
      (locality : ∀ i, min a (t i ^ k * b) * B ≤ f i * B)
  | proportional (B c : ℝ) (pos : 0 < B) (hc : 0 < c)
      (pair : a * B = c ^ k * b * B)
      (maximum : ∀ i, f i * B = (min c (t i)) ^ k * b * B)
  | divergent (B θ : ℝ) (m n : ℕ → ℝ) (pos : 0 < B)
      (sum : Tendsto (fun j => m j + n j) atTop atTop)
      (ratio : Tendsto (fun j => m j / (m j + n j)) atTop (𝓝 θ))
      (right : ∀ i, Tendsto (fun j => m j - t i * n j) atTop atTop →
          f i * B = t i ^ k * b * B)
      (left : ∀ i, Tendsto (fun j => m j - t i * n j) atTop atBot →
          f i * B = a * B)

/-- Eventual quantitative lower bound, including the one possible exception. -/
theorem density_bound {k : ℕ} {t f : ℕ → ℝ} {a b : ℝ}
    (ht : ∀ i, t i ∈ Set.Ioo (0:ℝ) 1) (hlim : Tendsto t atTop (𝓝 1))
    (h : TangentData k t f a b) :
    ∀ᶠ i in atTop, min a (t i ^ k * b) ≤ f i := by
  cases h with
  | away B pos locality =>
    exact Eventually.of_forall fun i => le_of_mul_le_mul_right (locality i) pos
  | proportional B c pos hc pair maximum =>
    have hp := mul_right_cancel₀ pos.ne' pair
    filter_upwards with i
    rw [mul_right_cancel₀ pos.ne' (maximum i)]
    rcases le_total c (t i) with hct | htc
    · rw [min_eq_left hct, ← hp]
      exact min_le_left _ _
    · rw [min_eq_right htc]
      exact min_le_right _ _
  | divergent B θ m n pos hs hq right left =>
    filter_upwards [avoid_tie θ ht hlim] with i hi
    rcases separation hs hq hi with h | h
    · rw [mul_right_cancel₀ pos.ne' (right i h)]
      exact min_le_right _ _
    · rw [mul_right_cancel₀ pos.ne' (left i h)]
      exact min_le_left _ _

/-- The limiting consequence of (4.10) in the extended nonnegative reals for use with Fatou. -/
theorem density_liminf {k : ℕ} {t f : ℕ → ℝ} {a b : ℝ}
    (ht : ∀ i, t i ∈ Set.Ioo (0:ℝ) 1) (htlim : Tendsto t atTop (𝓝 1))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : TangentData k t f a b) :
    (1 : ℝ≥0∞) ≤ Filter.liminf (fun i => ENNReal.ofReal (f i)) atTop := by
  have hn : Tendsto (fun i => min a (t i ^ k * b)) atTop (𝓝 (min a b)) := by
    simpa using (tendsto_const_nhds (x := a)).min ((htlim.pow k).mul_const b)
  have hL := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn).liminf_eq
  calc
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (min a b) := by
      simpa using ENNReal.ofReal_le_ofReal (le_min ha hb)
    _ = _ := hL.symm
    _ ≤ _ := liminf_le_liminf ((density_bound ht htlim h).mono fun i hi =>
      ENNReal.ofReal_le_ofReal hi)


/-- At a pole, the normalized dyadic oscillation is unbounded. Here D i is the
oscillation at scale 2⁻ⁱ times the initial radius, A i is the ball mean and
ρ = 1 / √2 in the paper. A uniform geometric majorant bounds A from below. -/
theorem oscillation_unbounded {A D : ℕ → ℝ} {C ρ : ℝ}
    (hpole : Tendsto A atTop atBot) (hC : 0 ≤ C)
    (hstep : ∀ i, |A (i+1) - A i| ≤ C * D i)
    (hρ : 0 < ρ) (hdec : ρ < 1) (B : ℝ) :
    ∃ i, B < D i / ρ ^ i := by
  by_contra! h
  let K := C * max 0 B / (1 - ρ)
  have hk : 0 ≤ K := div_nonneg (mul_nonneg hC (le_max_left _ _)) (by linarith)
  have hK : K * (1 - ρ) = C * max 0 B := div_mul_cancel₀ _ (by linarith)
  have hb (i : ℕ) : A 0 - K + K * ρ ^ i ≤ A i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd : D i ≤ max 0 B * ρ ^ i := (div_le_iff₀ (pow_pos hρ i)).mp
        ((h i).trans (le_max_right _ _))
      have h1 := (abs_le.mp (hstep i)).1
      have h2 := mul_le_mul_of_nonneg_left hd hC
      have h3 := congrArg (fun x => x * ρ ^ i) hK
      rw [pow_succ]
      linarith only [ih, h1, h2, h3]
  obtain ⟨i, hi⟩ := (hpole.eventually (eventually_lt_atBot (A 0 - K))).exists
  exact not_lt_of_ge ((le_add_of_nonneg_right
    (mul_nonneg hk (pow_pos hρ i).le)).trans (hb i)) hi

/-- Strict records of an unbounded real sequence exist arbitrarily far out. -/
theorem record_subsequence (y : ℕ → ℝ) (hu : ∀ B, ∃ i, B < y i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, 0 < y (φ j) ∧ ∀ i < φ j, y i < y (φ j) := by
  classical
  apply extraction_of_frequently_atTop (P := fun n => 0 < y n ∧ ∀ i < n, y i < y n)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨r, _, hr⟩ := Set.exists_max_image _ y (Set.finite_le_nat N)
    ⟨N, le_refl N⟩
  let h := hu (max 0 (y r))
  have hv : max 0 (y r) < y (Nat.find h) := Nat.find_spec h
  refine ⟨Nat.find h, ?_, (le_max_left _ _).trans_lt hv, ?_⟩
  · by_contra! hn
    exact not_lt_of_ge ((hr _ hn.le).trans (le_max_right _ _)) hv
  · intro i hi
    exact (le_of_not_gt (Nat.find_min h hi)).trans_lt hv

/-- Dyadic record radii and the estimate (4.4) simultaneously for every
permitted enlargement of each selected ball. -/
theorem record_scales {A D : ℕ → ℝ} {C ρ : ℝ}
    (hpole : Tendsto A atTop atBot) (hC : 0 ≤ C)
    (hstep : ∀ i, |A (i+1) - A i| ≤ C * D i)
    (hρ : 0 < ρ) (hdec : ρ < 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, 0 < D (φ j) ∧ ∀ i ≤ φ j, D (φ j - i) ≤ (1 / ρ) ^ i * D (φ j) := by
  obtain ⟨φ, hφ, hv⟩ := record_subsequence (fun i => D i / ρ ^ i)
    (oscillation_unbounded hpole hC hstep hρ hdec)
  refine ⟨φ, hφ, fun j => ⟨?_, ?_⟩⟩
  · simpa using (lt_div_iff₀ (pow_pos hρ (φ j))).mp (hv j).1
  · intro i hi
    have h : D (φ j - i) / ρ ^ (φ j - i) ≤ D (φ j) / ρ ^ (φ j) := by
      rcases eq_or_lt_of_le (Nat.sub_le (φ j) i) with he | hl
      · rw [he]
      · exact ((hv j).2 _ hl).le
    have h' := (div_le_div_iff₀ (pow_pos hρ (φ j - i)) (pow_pos hρ (φ j))).mp h
    rw [show ρ ^ (φ j) = ρ ^ (φ j - i) * ρ ^ i by
      rw [← pow_add, Nat.sub_add_cancel hi]] at h'
    rw [one_div_pow, one_div, inv_mul_eq_div]
    apply (le_div_iff₀ (pow_pos hρ i)).mpr
    apply le_of_mul_le_mul_right _ (pow_pos hρ (φ j - i))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h'



section Maxima

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The error from the discarded branch of the maximum tends to zero on
each ball. The clipping allows the scalar sequence d to start negative. -/
theorem clipped_error {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun j => ∫ x, max (u x - v x - d j) 0 ∂μ) atTop (𝓝 0) := by
  let D := fun j => max (d j) 0
  let F := fun (j : ℕ) x => max (u x - v x - D j) 0
  have hF : ∀ j, Integrable (F j) μ :=
    fun j => ((hu.sub hv).sub (integrable_const (D j))).sup (integrable_const 0)
  have hdom (j : ℕ) : ∀ᵐ x ∂μ, ‖F j x‖ ≤ |u x - v x| := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F j x from le_max_right _ _)]
    exact max_le ((sub_le_self _ (le_max_right _ _)).trans (le_abs_self _)) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
    apply Eventually.of_forall
    intro x
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [hd.eventually (eventually_ge_atTop (u x - v x))] with j hj
    exact (max_eq_right (sub_nonpos.mpr (hj.trans (le_max_left _ _)))).symm
  have hc := tendsto_integral_of_dominated_convergence
    (fun x => |u x - v x|) (fun j => (hF j).aestronglyMeasurable)
    (hu.sub hv).abs hdom hlim
  simp only [integral_zero] at hc
  apply hc.congr'
  filter_upwards [hd.eventually (eventually_ge_atTop (0:ℝ))] with j hj
  simp only [F, D, max_eq_left hj]

/-- Pointwise error estimate for the separated maximum. -/
theorem max_error (x y a b d : ℝ) :
    |max (x - d) y - b| ≤ |x - a| + |y - b| + max (a - b - d) 0 := by
  have h1 := (abs_le.mp (abs_max_sub_max_le_abs (x - d) (a - d) y))
  have h2 := (abs_le.mp (abs_max_sub_max_le_abs y b (a - d)))
  rw [max_comm y (a - d), max_comm b (a - d)] at h2
  have h3 : max (a - d) b - b = max (a - b - d) 0 := by
    rcases le_total (a - d) b with h | h
    · rw [max_eq_right h, max_eq_right (show a - b - d ≤ 0 by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (show 0 ≤ a - b - d by linarith)]
      ring
  have h4 : |x - d - (a - d)| = |x - a| := by ring_nf
  rw [h4] at h1
  exact abs_le.mpr ⟨by linarith [le_max_right (a - b - d) 0], by linarith⟩

/-- Local L¹ convergence when the first branch translates to minus infinity.
Interchanging the arguments gives the other sign of separation. -/
theorem separated_max_l1 {u v : X → ℝ} {U V : ℕ → X → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hU : ∀ j, Integrable (U j) μ) (hV : ∀ j, Integrable (V j) μ)
    (h1 : Tendsto (fun j => ∫ x, |U j x - u x| ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun j => ∫ x, |V j x - v x| ∂μ) atTop (𝓝 0))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun j => ∫ x, |max (U j x - d j) (V j x) - v x| ∂μ) atTop (𝓝 0) := by
  have hc := (h1.add h2).add (clipped_error hu hv hd)
  simp only [add_zero] at hc
  apply (tendsto_const_nhds (x := (0:ℝ))).squeeze hc
  · intro j
    exact integral_nonneg fun _ => abs_nonneg _
  · intro j
    have hi : Integrable (fun x => |U j x - u x|) μ := ((hU j).sub hu).abs
    have hj : Integrable (fun x => |V j x - v x|) μ := ((hV j).sub hv).abs
    have he : Integrable (fun x => max (u x - v x - d j) 0) μ :=
      ((hu.sub hv).sub (integrable_const (d j))).sup (integrable_const 0)
    have hm : Integrable (fun x => |max (U j x - d j) (V j x) - v x|) μ :=
      ((((hU j).sub (integrable_const (d j))).sup (hV j)).sub hv).abs
    have hle := integral_mono hm ((hi.add hj).add he)
      (fun x => max_error (U j x) (V j x) (u x) (v x) (d j))
    exact hle.trans_eq ((integral_add (hi.add hj) he).trans
      (congrArg (· + _) (integral_add hi hj)))

end Maxima


section Tangents

variable {X : Type*} [MeasurableSpace X]

/-- Local L¹ convergence relative to a chosen exhaustion by finite measures.
Take normalized volume on balls of radii R+1 and extend the rescaled functions
by zero beyond compact subsets exhausting their domains. -/
structure LocalL1 (vol : ℕ → Measure X) (U : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  seq : ∀ R j, Integrable (U j) (vol R)
  lim : ∀ R, Integrable u (vol R)
  conv : ∀ R, Tendsto (fun j => ∫ x, |U j x - u x| ∂vol R) atTop (𝓝 0)

variable {vol : ℕ → Measure X} {U V : ℕ → X → ℝ} {u v : X → ℝ}

theorem LocalL1.const_mul (hu : LocalL1 vol U u) (r : ℝ) :
    LocalL1 vol (fun j x => r * U j x) (fun x => r * u x) := by
  refine ⟨fun R j => (hu.seq R j).const_mul r, fun R => (hu.lim R).const_mul r, ?_⟩
  intro R
  simp only [← mul_sub, abs_mul, integral_const_mul]
  simpa using (hu.conv R).const_mul |r|

theorem LocalL1.integrals (hu : LocalL1 vol U u) (R : ℕ) :
    Tendsto (fun j => ∫ x, U j x ∂vol R) atTop (𝓝 (∫ x, u x ∂vol R)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_const_nhds (x := (0:ℝ))).squeeze (hu.conv R)
  · exact fun _ => norm_nonneg _
  · intro j
    dsimp
    rw [← integral_sub (hu.seq R j) (hu.lim R)]
    exact abs_integral_le_integral_abs

theorem LocalL1.abs (hu : LocalL1 vol U u) :
    LocalL1 vol (fun j x => |U j x|) (fun x => |u x|) := by
  refine ⟨fun R j => (hu.seq R j).abs, fun R => (hu.lim R).abs, ?_⟩
  intro R
  apply (tendsto_const_nhds (x := (0:ℝ))).squeeze (hu.conv R)
  · exact fun _ => integral_nonneg fun _ => abs_nonneg _
  · exact fun j => integral_mono (((hu.seq R j).abs.sub (hu.lim R).abs).abs)
      (((hu.seq R j).sub (hu.lim R)).abs) fun x => abs_abs_sub_abs_le _ _

/-- Nontriviality of the tangent from (4.2), (4.3) and (4.9), assuming the Liouville
conclusion for these two limits when their Hessian measure is zero. -/
theorem nonzero_tangent [IsProbabilityMeasure (vol 0)]
    (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    (hmeanu : ∀ j, (∫ x, U j x ∂vol 0) = 0)
    (hmeanv : ∀ j, (∫ x, V j x ∂vol 0) = 0)
    (hnorm : ∀ j, (∫ x, |U j x| ∂vol 0) + (∫ x, |V j x| ∂vol 0) = 1)
    {β : Measure X} {H : (X → ℝ) → Measure X} {a b : ℝ≥0∞}
    (hp : H u = a • β) (hq : H v = b • β)
    (hlu : H u = 0 → ∃ c, ∀ᵐ x ∂vol 0, u x = c)
    (hlv : H v = 0 → ∃ c, ∀ᵐ x ∂vol 0, v x = c) :
    β ≠ 0 := by
  intro he
  obtain ⟨c, hc⟩ := hlu (by rw [hp, he, smul_zero])
  obtain ⟨d, hd⟩ := hlv (by rw [hq, he, smul_zero])
  have h1 : (∫ x, u x ∂vol 0) = 0 := tendsto_nhds_unique (hu.integrals 0)
    (by simp [hmeanu])
  have h2 : (∫ x, v x ∂vol 0) = 0 := tendsto_nhds_unique (hv.integrals 0)
    (by simp [hmeanv])
  have h3 : (∫ x, |u x| ∂vol 0) + (∫ x, |v x| ∂vol 0) = 1 :=
    tendsto_nhds_unique ((hu.abs.integrals 0).add (hv.abs.integrals 0))
      (by simp [hnorm])
  rw [integral_congr_ae (show u =ᵐ[vol 0] fun _ => c from hc)] at h1
  rw [integral_congr_ae (show v =ᵐ[vol 0] fun _ => d from hd)] at h2
  simp at h1 h2
  rw [integral_congr_ae (show (fun x => |u x|) =ᵐ[vol 0] fun _ => |c| from
         hc.mono fun x hx => congrArg (|·|) hx),
      integral_congr_ae (show (fun x => |v x|) =ᵐ[vol 0] fun _ => |d| from
         hd.mono fun x hx => congrArg (|·|) hx)] at h3
  simp [h1, h2] at h3

variable [∀ R, IsFiniteMeasure (vol R)]

theorem LocalL1.separated (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    LocalL1 vol (fun j x => max (U j x - d j) (V j x)) v := by
  refine ⟨?_, hv.lim, ?_⟩
  · exact fun R j => ((hu.seq R j).sub (integrable_const (d j))).sup (hv.seq R j)
  · exact fun R => separated_max_l1 (hu.lim R) (hv.lim R) (hu.seq R) (hv.seq R)
      (hu.conv R) (hv.conv R) hd

/-- Maximum of the two uncentered approximants in centered variables. -/
def uncenteredMax (U V : ℕ → X → ℝ) (m n : ℕ → ℝ) (r : ℝ) (j : ℕ) (x : X) :=
  max (U j x - m j) (r * (V j x - n j))

theorem max_right_l1 (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    {m n : ℕ → ℝ} {r : ℝ} (hd : Tendsto (fun j => m j - r * n j) atTop atTop) :
    LocalL1 vol (fun j x => uncenteredMax U V m n r j x + r * n j)
      (fun x => r * v x) := by
  have he : (fun j x => uncenteredMax U V m n r j x + r * n j) =
      fun j x => max (U j x - (m j - r * n j)) (r * V j x) := by
    funext j x
    rw [uncenteredMax, ← max_add_add_right]
    congr 1 <;> ring
  rw [he]
  exact hu.separated (hv.const_mul r) hd

theorem max_left_l1 (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    {m n : ℕ → ℝ} {r : ℝ} (hd : Tendsto (fun j => m j - r * n j) atTop atBot) :
    LocalL1 vol (fun j x => uncenteredMax U V m n r j x + m j) u := by
  have he : (fun j x => uncenteredMax U V m n r j x + m j) =
      fun j x => max (r * V j x - -(m j - r * n j)) (U j x) := by
    funext j x
    rw [uncenteredMax, ← max_add_add_right, max_comm]
    congr 1 <;> ring
  rw [he]
  exact (hv.const_mul r).separated hu (tendsto_neg_atBot_atTop.comp hd)

omit [∀ R, IsFiniteMeasure (vol R)] in
theorem LocalL1.subseq (hu : LocalL1 vol U u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LocalL1 vol (U ∘ φ) u := by
  exact ⟨fun R j => hu.seq R (φ j), hu.lim, fun R => (hu.conv R).comp hφ.tendsto_atTop⟩

theorem LocalL1.sub_constants (hu : LocalL1 vol U u) {m : ℕ → ℝ} {M : ℝ}
    (hm : Tendsto m atTop (𝓝 M)) :
    LocalL1 vol (fun j x => U j x - m j) (fun x => u x - M) := by
  refine ⟨fun R j => (hu.seq R j).sub (integrable_const _),
    fun R => (hu.lim R).sub (integrable_const _), ?_⟩
  intro R
  have hc : Tendsto (fun j => ∫ _ : X, |m j - M| ∂vol R) atTop (𝓝 0) := by
    simp only [integral_const, smul_eq_mul]
    simpa using ((hm.sub_const M).abs.const_mul ((vol R).real Set.univ))
  have hsum := (hu.conv R).add hc
  simp only [add_zero] at hsum
  apply (tendsto_const_nhds (x := (0:ℝ))).squeeze hsum
  · exact fun _ => integral_nonneg fun _ => abs_nonneg _
  · intro j
    have hi : Integrable (fun x => |U j x - u x|) (vol R) := ((hu.seq R j).sub (hu.lim R)).abs
    have hj : Integrable (fun _ : X => |m j - M|) (vol R) := integrable_const _
    have he : Integrable (fun x => |U j x - m j - (u x - M)|) (vol R) :=
      (((hu.seq R j).sub (integrable_const _)).sub ((hu.lim R).sub (integrable_const _))).abs
    refine (integral_mono he (hi.add hj) ?_).trans_eq (integral_add hi hj)
    intro x
    change |U j x - m j - (u x - M)| ≤ |U j x - u x| + |m j - M|
    rw [show U j x - m j - (u x - M) = (U j x - u x) - (m j - M) by ring]
    exact abs_sub _ _

omit [∀ R, IsFiniteMeasure (vol R)] in
theorem LocalL1.maxima (hu : LocalL1 vol U u) (hv : LocalL1 vol V v) :
    LocalL1 vol (fun j x => max (U j x) (V j x)) (fun x => max (u x) (v x)) := by
  refine ⟨fun R j => (hu.seq R j).sup (hv.seq R j), fun R => (hu.lim R).sup (hv.lim R), ?_⟩
  intro R
  have hsum := (hu.conv R).add (hv.conv R)
  simp only [add_zero] at hsum
  apply (tendsto_const_nhds (x := (0:ℝ))).squeeze hsum
  · exact fun _ => integral_nonneg fun _ => abs_nonneg _
  · intro j
    have hi := ((hu.seq R j).sub (hu.lim R)).abs
    have hj := ((hv.seq R j).sub (hv.lim R)).abs
    have he := (((hu.seq R j).sup (hv.seq R j)).sub ((hu.lim R).sup (hv.lim R))).abs
    refine (integral_mono he (hi.add hj) ?_).trans_eq (integral_add hi hj)
    intro x
    have h := abs_max_sub_max_le_abs (V j x) (v x) (u x)
    rw [max_comm (V j x), max_comm (v x)] at h
    exact (abs_sub_le (max (U j x) (V j x)) (max (u x) (V j x))
      (max (u x) (v x))).trans (add_le_add (abs_max_sub_max_le_abs _ _ _) h)

omit [∀ R, IsFiniteMeasure (vol R)] in
theorem positive_finite_piece {β : Measure X} [SigmaFinite β]
    {E : Set X} (h : β E ≠ 0) :
    ∃ S ⊆ E, β S ≠ 0 ∧ β S ≠ ∞ := by
  have he : (⋃ j, E ∩ spanningSets β j) = E := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  by_contra! hneg
  apply h
  rw [← he]
  apply measure_iUnion_null
  intro j
  by_contra hn
  have hlt := (measure_mono (μ := β) (Set.inter_subset_right (s := E))).trans_lt
    (measure_spanningSets_lt_top β j)
  exact hlt.ne (hneg _ Set.inter_subset_left hn)

theorem mass_readout {β : Measure X} {z : ℝ} (hz : 0 ≤ z) (S : Set X) :
    ((ENNReal.ofReal z • β) S).toReal = z * (β S).toReal := by
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz]

/-- The identification of any translated maximum limit supplied by
differentiation of measures and weak continuity. The PDE input is explicit. -/
def IdentifiesMax (vol : ℕ → Measure X) (H : (X → ℝ) → Measure X) (β : Measure X)
    (U V : ℕ → X → ℝ) (m n t f : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) (d : ℕ → ℝ) (w : X → ℝ),
    LocalL1 vol (fun j x => uncenteredMax U V m n (t i) j x + d j) w →
    H w = ENNReal.ofReal (f i) • β

variable {H : (X → ℝ) → Measure X} {β : Measure X} [SigmaFinite β]
    {m n t f : ℕ → ℝ} {a b θ : ℝ} {k : ℕ}

/-- The divergent branch from genuine local L¹ convergence of both centered
sequences, the two Hessian identities, homogeneity and weak identification. -/
theorem divergent_data (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    (hβ : β Set.univ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ i, 0 < t i) (hf : ∀ i, 0 ≤ f i)
    (hpair : H u = ENNReal.ofReal a • β) (hpair' : H v = ENNReal.ofReal b • β)
    (hom : ∀ r : ℝ, 0 < r → H (fun x => r * v x) = ENNReal.ofReal (r ^ k) • H v)
    (hid : IdentifiesMax vol H β U V m n t f)
    (hs : Tendsto (fun j => m j + n j) atTop atTop)
    (hq : Tendsto (fun j => m j / (m j + n j)) atTop (𝓝 θ)) :
    TangentData k t f a b := by
  obtain ⟨S, _, hS, hfS⟩ := positive_finite_piece hβ
  refine .divergent (β S).toReal θ m n (ENNReal.toReal_pos hS hfS) hs hq ?_ ?_
  · intro i hd
    have he := hid i _ _ (max_right_l1 hu hv hd)
    rw [hom _ (ht i), hpair', smul_smul, ← ENNReal.ofReal_mul (pow_pos (ht i) k).le] at he
    rw [← mass_readout (hf i), ← mass_readout (mul_nonneg (pow_pos (ht i) k).le hb), he]
  · intro i hd
    have he := hid i _ _ (max_left_l1 hu hv hd)
    rw [← mass_readout (hf i), ← mass_readout ha, ← he, hpair]

/-- Auxiliary combination, evaluated on finite almost everywhere representatives. -/
noncomputable def mix (w z : X → ℝ) : X → ℝ := fun x =>
  w x + z x + w x * z x / (w x + z x)

/-- Remaining inputs for a bounded pair of limiting means. The functions w,z
are real-valued representatives away from null sets for ball volume. The set P
of common poles is specified separately since changing representatives on a
volume-null set need not preserve pointwise values on the support of β. -/
structure BoundedTheory (vol : ℕ → Measure X) (H : (X → ℝ) → Measure X)
    (β : Measure X) (k : ℕ) (w z : X → ℝ) (P : Set X) : Prop where
  measurable : MeasurableSet P
  sign : ∀ R, ∀ᵐ x ∂vol R, z x ≤ 0
  homogeneous : ∀ r : ℝ, 0 < r →
    H (fun x => r * z x) = ENNReal.ofReal (r ^ k) • H z
  congr : ∀ w₁ w₂ : X → ℝ, (∀ R, ∀ᵐ x ∂vol R, w₁ x = w₂ x) → H w₁ = H w₂
  locality : ∀ r : ℝ, 0 < r → ∀ ν : Measure X, ν ≤ H w →
      ν ≤ H (fun x => r * z x) → ν.restrict Pᶜ ≤ H (fun x => max (w x) (r * z x))
  auxiliary : ∃ g : ℝ≥0∞, H (mix w z) = g • β

structure BoundedInputs (vol : ℕ → Measure X) (H : (X → ℝ) → Measure X)
    (β : Measure X) (k : ℕ) (w z : X → ℝ) (P : Set X) : Prop extends
    BoundedTheory vol H β k w z P where
  rigidity : H (mix w z) Pᶜ = 0 → ∃ c : ℝ, 0 < c ∧
      ∀ R, ∀ᵐ x ∂vol R, w x = c * z x

omit [∀ R, IsFiniteMeasure (vol R)] in
theorem bounded_limit_data {w z : X → ℝ} {P : Set X}
    (hβ : β Set.univ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ i, 0 < t i) (hf : ∀ i, 0 ≤ f i)
    (hw : H w = ENNReal.ofReal a • β) (hz : H z = ENNReal.ofReal b • β)
    (hmax : ∀ i, H (fun x => max (w x) (t i * z x)) = ENNReal.ofReal (f i) • β)
    (h : BoundedInputs vol H β k w z P) :
    TangentData k t f a b := by
  have hom (r : ℝ) (hr : 0 < r) :
      H (fun x => r * z x) = ENNReal.ofReal (r ^ k * b) • β := by
    rw [h.homogeneous r hr, hz, smul_smul, ENNReal.ofReal_mul (pow_pos hr k).le]
  by_cases hsing : β Pᶜ = 0
  · obtain ⟨g, hg⟩ := h.auxiliary
    obtain ⟨c, hc, hcprop⟩ := h.rigidity (by rw [hg, smul_apply, hsing, smul_zero])
    obtain ⟨S, _, hS, hfS⟩ := positive_finite_piece hβ
    refine .proportional (β S).toReal c (ENNReal.toReal_pos hS hfS) hc ?_ ?_
    · rw [← mass_readout ha, ← mass_readout (mul_nonneg (pow_pos hc k).le hb),
        ← hw, ← hom c hc, h.congr w (fun x => c * z x) hcprop]
    · intro i
      have hp := lt_min hc (ht i)
      have he : H (fun x => max (w x) (t i * z x)) =
          H (fun x => min c (t i) * z x) := by
        apply h.congr
        intro R
        filter_upwards [hcprop R, h.sign R] with x hx hn
        rw [hx]
        rcases le_total c (t i) with hl | hl
        · rw [min_eq_left hl, max_eq_left (mul_le_mul_of_nonpos_right hl hn)]
        · rw [min_eq_right hl, max_eq_right (mul_le_mul_of_nonpos_right hl hn)]
      rw [← mass_readout (hf i), ← mass_readout (mul_nonneg (pow_pos hp k).le hb),
        ← hmax i, ← hom _ hp, he]
  · obtain ⟨S, hsub, hS, hfS⟩ := positive_finite_piece hsing
    refine .away (β S).toReal (ENNReal.toReal_pos hS hfS) ?_
    intro i
    let d := min a (t i ^ k * b)
    have hd : 0 ≤ d := le_min ha (mul_nonneg (pow_pos (ht i) k).le hb)
    have hmono (r : ℝ) (hr : d ≤ r) :
        ENNReal.ofReal d • β ≤ ENNReal.ofReal r • β := by
      apply Measure.le_iff.mpr
      intro A _
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _
    have hloc := h.locality (t i) (ht i) (ENNReal.ofReal d • β)
      (by rw [hw]; exact hmono _ (min_le_left _ _))
      (by rw [hom _ (ht i)]; exact hmono _ (min_le_right _ _))
    have hle := Measure.le_iff'.mp hloc S
    rw [Measure.restrict_apply' h.measurable.compl, Set.inter_eq_self_of_subset_left hsub,
      hmax i] at hle
    rw [← mass_readout hd, ← mass_readout (hf i)]
    exact ENNReal.toReal_mono (by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfS) hle

/-- The convergent-means branch, passing to the maximum by local L¹
continuity. The limit inputs state precisely what is needed at the common
poles and on their complement. -/
theorem bounded_data (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    (hβ : β Set.univ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ i, 0 < t i) (hf : ∀ i, 0 ≤ f i)
    (hid : IdentifiesMax vol H β U V m n t f)
    {M N : ℝ} (hm : Tendsto m atTop (𝓝 M)) (hn : Tendsto n atTop (𝓝 N))
    (hw : H (fun x => u x - M) = ENNReal.ofReal a • β)
    (hz : H (fun x => v x - N) = ENNReal.ofReal b • β)
    {P : Set X} (h : BoundedInputs vol H β k (fun x => u x - M) (fun x => v x - N) P) :
    TangentData k t f a b := by
  apply bounded_limit_data hβ ha hb ht hf hw hz _ h
  intro i
  apply hid i (fun _ => 0)
  simp only [uncenteredMax, add_zero]
  exact (hu.sub_constants hm).maxima ((hv.sub_constants hn).const_mul _)

/-- For nonnegative centering constants, extract either finite limits for
both or a diverging sum and a limiting fraction. -/
theorem mean_subsequence (hm : ∀ j, 0 ≤ m j) (hn : ∀ j, 0 ≤ n j) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M N : ℝ,
      Tendsto (m ∘ φ) atTop (𝓝 M) ∧ Tendsto (n ∘ φ) atTop (𝓝 N)) ∨
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun j => m (φ j) + n (φ j)) atTop atTop ∧
      Tendsto (fun j => m (φ j) / (m (φ j) + n (φ j))) atTop (𝓝 q)) := by
  by_cases hb : ∃ K, ∀ j, m j + n j ≤ K
  · obtain ⟨K, hK⟩ := hb
    have hin (j : ℕ) : (m j, n j) ∈ Set.Icc (0:ℝ) K ×ˢ Set.Icc (0:ℝ) K :=
      ⟨⟨hm j, by linarith [hK j, hn j]⟩, ⟨hn j, by linarith [hK j, hm j]⟩⟩
    obtain ⟨p, _, φ, hφ, ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hin
    exact .inl ⟨φ, hφ, p.1, p.2, ((continuous_fst.tendsto p).comp ht), ((continuous_snd.tendsto p).comp ht)⟩
  · push Not at hb
    obtain ⟨φ, hφ, hv⟩ := record_subsequence (fun j => m j + n j) hb
    have hs : Tendsto (fun j => m (φ j) + n (φ j)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro B
      obtain ⟨i, hi⟩ := hb B
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with j hj
      exact (hi.trans ((hv j).2 i hj)).le
    have hfrac (j : ℕ) : m (φ j) / (m (φ j) + n (φ j)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (hm _) (hv j).1.le, (div_le_iff₀ (hv j).1).mpr
        (by rw [one_mul]; exact le_add_of_nonneg_right (hn _))⟩
    obtain ⟨q, hq, ψ, hψ, hf⟩ := isCompact_Icc.tendsto_subseq hfrac
    exact .inr ⟨φ ∘ ψ, hφ.comp hψ, q, hq, hs.comp hψ.tendsto_atTop, hf⟩

/-- An abstract version of the reduction after extraction of the centered
blow-up. All hypotheses for the unformalized PDE part are listed here.
Identification is required along subsequences, since maxima need not become
locally L¹ convergent along the original sequence after translation. -/
theorem tangent_data_of_limits (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    (hβ : β Set.univ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ i, 0 < t i) (hf : ∀ i, 0 ≤ f i)
    (hm : ∀ j, 0 ≤ m j) (hn : ∀ j, 0 ≤ n j)
    (hp : H u = ENNReal.ofReal a • β) (hq : H v = ENNReal.ofReal b • β)
    (hom : ∀ r : ℝ, 0 < r → H (fun x => r * v x) = ENNReal.ofReal (r ^ k) • H v)
    (shift : ∀ (w : X → ℝ) (r : ℝ), H (fun x => w x - r) = H w)
    (hid : ∀ φ : ℕ → ℕ, StrictMono φ →
      IdentifiesMax vol H β (U ∘ φ) (V ∘ φ) (m ∘ φ) (n ∘ φ) t f)
    (hbound : ∀ (φ : ℕ → ℕ) (M N : ℝ), StrictMono φ →
      Tendsto (m ∘ φ) atTop (𝓝 M) → Tendsto (n ∘ φ) atTop (𝓝 N) →
      ∃ P, BoundedInputs vol H β k (fun x => u x - M) (fun x => v x - N) P) :
    TangentData k t f a b := by
  rcases mean_subsequence hm hn with ⟨φ, hφ, M, N, hM, hN⟩ | ⟨φ, hφ, θ, _, hs, hθ⟩
  · obtain ⟨P, hP⟩ := hbound φ M N hφ hM hN
    exact bounded_data (hu.subseq hφ) (hv.subseq hφ) hβ ha hb ht hf (hid φ hφ)
      hM hN ((shift u M).trans hp) ((shift v N).trans hq) hP
  · exact divergent_data (hu.subseq hφ) (hv.subseq hφ) hβ ha hb ht hf hp hq
      hom (hid φ hφ) hs hθ

end Tangents


local notation:max "Space" d:max => EuclideanSpace ℝ (Fin d)

/-- Data to be constructed from a blow-up at a typical common pole. The
space is Euclidean with its volume measure. The input contains neither a
nonzero tangent assumption nor an estimate on the liminf of the densities.
Normalized ball volume is indexed starting at the unit ball. -/
structure TangentWitness (dim k : ℕ) (t f : ℕ → ℝ) where
  vol : ℕ → Measure (Space dim)
  absolute : ∀ R, vol R ≪ volume
  finite : ∀ R, IsFiniteMeasure (vol R)
  normalized : IsProbabilityMeasure (vol 0)
  H : (Space dim → ℝ) → Measure (Space dim)
  β : Measure (Space dim)
  sigmaFinite : SigmaFinite β
  a : ℝ
  b : ℝ
  ha : 1 ≤ a
  hb : 1 ≤ b
  hf : ∀ i, 0 ≤ f i
  m : ℕ → ℝ
  n : ℕ → ℝ
  hm : ∀ j, 0 ≤ m j
  hn : ∀ j, 0 ≤ n j
  U : ℕ → Space dim → ℝ
  V : ℕ → Space dim → ℝ
  u : Space dim → ℝ
  v : Space dim → ℝ
  centeredU : LocalL1 vol U u
  centeredV : LocalL1 vol V v
  meanU : ∀ j, (∫ x, U j x ∂vol 0) = 0
  meanV : ∀ j, (∫ x, V j x ∂vol 0) = 0
  oscillation : ∀ j, (∫ x, |U j x| ∂vol 0) + (∫ x, |V j x| ∂vol 0) = 1
  pairU : H u = ENNReal.ofReal a • β
  pairV : H v = ENNReal.ofReal b • β
  liouvilleU : H u = 0 → ∃ c, ∀ᵐ x ∂vol 0, u x = c
  liouvilleV : H v = 0 → ∃ c, ∀ᵐ x ∂vol 0, v x = c
  homogeneous : ∀ r : ℝ, 0 < r → H (fun x => r * v x) = ENNReal.ofReal (r ^ k) • H v
  shift : ∀ (w : Space dim → ℝ) (r : ℝ), H (fun x => w x - r) = H w
  identify : ∀ φ : ℕ → ℕ, StrictMono φ →
    IdentifiesMax vol H β (U ∘ φ) (V ∘ φ) (m ∘ φ) (n ∘ φ) t f
  bounded : ∀ (φ : ℕ → ℕ) (M N : ℝ), StrictMono φ →
    Tendsto (m ∘ φ) atTop (𝓝 M) → Tendsto (n ∘ φ) atTop (𝓝 N) →
    ∃ P, BoundedTheory vol H β k (fun x => u x - M) (fun x => v x - N) P ∧
      (H (mix (fun x => u x - M) (fun x => v x - N)) Pᶜ = 0 →
       Nonempty (RigidityWitness dim k (fun x => u x - M) (fun x => v x - N)
         (H (mix (fun x => u x - M) (fun x => v x - N))) P))

/-- Pass from a normalized blow-up to the alternatives in the density proof.
The tangent is forced to be nonzero before either branch is used. -/
theorem TangentWitness.toTangent {dim k : ℕ} {t f : ℕ → ℝ}
    (W : TangentWitness dim k t f) (ht : ∀ i, 0 < t i) :
    ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ TangentData k t f a b := by
  let : ∀ R, IsFiniteMeasure (W.vol R) := W.finite
  let : IsProbabilityMeasure (W.vol 0) := W.normalized
  let : SigmaFinite W.β := W.sigmaFinite
  have hβ : W.β Set.univ ≠ 0 := by
    intro hzero
    apply nonzero_tangent W.centeredU W.centeredV W.meanU W.meanV W.oscillation
      W.pairU W.pairV W.liouvilleU W.liouvilleV
    ext S
    exact le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq hzero)
      (by simp)
  refine ⟨W.a, W.b, W.ha, W.hb, tangent_data_of_limits W.centeredU W.centeredV hβ
    (zero_le_one.trans W.ha) (zero_le_one.trans W.hb) ht W.hf W.hm W.hn
    W.pairU W.pairV W.homogeneous W.shift W.identify ?_⟩
  intro φ M N hφ hM hN
  obtain ⟨P, hbase, estimates⟩ := W.bounded φ M N hφ hM hN
  refine ⟨P, hbase, ?_⟩
  intro hc
  obtain ⟨D⟩ := estimates hc
  exact (D.inputs hc).of_ac W.vol W.absolute


end Hessian.Rescaling
