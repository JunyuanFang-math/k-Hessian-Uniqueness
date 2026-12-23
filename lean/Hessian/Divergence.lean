import Hessian.Error
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Divergence error in Lemma 3.3

We start from the polarized representation of the divergence, with
positive semidefinite summands P and Q adding to the Newton tensor.
The divergence density is normalized by d = n - j, as in RadialData.
-/

open Matrix MeasureTheory Filter Hessian.MatrixPart Hessian.Descent Hessian.Error
namespace Hessian.Divergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem form_nonneg {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (p : ι → ℝ) :
    0 ≤ p ⬝ᵥ (P *ᵥ p) := by
  simpa using hP.dotProduct_mulVec_nonneg p

omit [DecidableEq ι] in
theorem psd_schwarz {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (u p : ι → ℝ) :
    (u ⬝ᵥ (P *ᵥ p)) ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * (p ⬝ᵥ (P *ᵥ p)) := by
  have hcomm : p ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ p) := by
    simpa using hP.isHermitian.star_dotProduct_mulVec_comm p u
  have h : ∀ t : ℝ, 0 ≤ (u ⬝ᵥ (P *ᵥ u)) * (t*t) + (2 * (u ⬝ᵥ (P *ᵥ p))) * t +
      (p ⬝ᵥ (P *ᵥ p)) := by
    intro t
    have hn := form_nonneg hP (t • u + p)
    rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, hcomm] at hn
    simp only [smul_eq_mul] at hn
    linarith only [hn]
  have hdis := discrim_le_zero h
  unfold discrim at hdis
  linarith only [hdis]

theorem psd_trace {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (p : ι → ℝ) :
    (P *ᵥ p) ⬝ᵥ (P *ᵥ p) ≤ P.trace * (p ⬝ᵥ (P *ᵥ p)) := by
  rw [trace_basis, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa only [single_dotProduct, one_mul, sq] using psd_schwarz hP (Pi.single i 1) p

/-- Trace of the Newton tensor itself, in the principal minor convention. -/
theorem tensor_trace {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (j : ℕ) :
    (tensor A j).trace = gap ι j * sigma A j := by
  obtain ⟨U, x, hU, hu, hd⟩ := orthogonal_diag A hA
  have hrow (i : ι) : ∑ l, (U *ᵥ Pi.single l 1) i ^ 2 = 1 := by
    have hr := congrArg (fun M => M i i) hu
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hr
    simpa [Matrix.mulVec_single, sq, Matrix.col] using hr
  have he (w : ι → ℝ) : newtonForm A w j =
      ∑ i, (U *ᵥ w) i ^ 2 * E x (Finset.univ.erase i) (j+1) := by
    rw [← rotate_form hU, hd, newtonForm]
    simp_rw [sigma_rank_diagonal, deriv_affine]
  rw [trace_basis, ← rotate_sigma hU A j, hd]
  simp_rw [tensor_form hA, he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hrow, one_mul]
  rw [trace_formula, Finset.card_univ, sigma, pencil_diag, det_diagonal]
  rfl

omit [DecidableEq ι] in
theorem convex_norm {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (v w : ι → ℝ) :
    ((1-r) • v - r • w) ⬝ᵥ ((1-r) • v - r • w) ≤ v ⬝ᵥ v + w ⬝ᵥ w := by
  rw [dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hr0 := hr.1
  have hr1 := sub_nonneg.mpr hr.2
  linarith only [mul_nonneg (mul_nonneg hr0 hr1) (sq_nonneg (v i + w i)),
    mul_nonneg hr0 (sq_nonneg (v i)), mul_nonneg hr1 (sq_nonneg (w i))]

theorem polarized_bound {A P Q : Matrix ι ι ℝ} {r : ℝ} {j : ℕ}
    (hA : Aᵀ = A) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hs : P + Q = tensor A j)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (p : ι → ℝ) :
    ((1-r) • (P *ᵥ p) - r • (Q *ᵥ p)) ⬝ᵥ ((1-r) • (P *ᵥ p) - r • (Q *ᵥ p)) ≤
      gap ι j * sigma A j * newtonForm A p j := by
  apply (convex_norm hr (P *ᵥ p) (Q *ᵥ p)).trans
  apply (add_le_add (psd_trace hP p) (psd_trace hQ p)).trans
  rw [← tensor_trace hA, ← tensor_form hA p, ← hs, trace_add, add_mulVec, dotProduct_add]
  linarith only [mul_nonneg hP.trace_nonneg (form_nonneg hQ p),
    mul_nonneg hQ.trace_nonneg (form_nonneg hP p)]

/-- The polarized representation in the proof of Lemma 3.3. Here
D denotes the vector of column divergences, before division by d. -/
structure Polarized (A : Matrix ι ι ℝ) (p : ι → ℝ) (z : ℝ) (j : ℕ) (D : ι → ℝ) : Prop where
  symmetric : Aᵀ = A
  representation : ∃ (P Q : Matrix ι ι ℝ) (r : ℝ),
    P.PosSemidef ∧ Q.PosSemidef ∧ P + Q = tensor A j ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧
    D = ((j : ℝ) / z) • ((1-r) • (P *ᵥ p) - r • (Q *ᵥ p))

/-- The integral error density in the radial comparison. -/
noncomputable def density (D : ι → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (D ⬝ᵥ D) / gap ι j

omit [DecidableEq ι] in
theorem density_eq_norm (D : ι → ℝ) (j : ℕ) :
    density D j = ‖(WithLp.toLp 2 D : EuclideanSpace ℝ ι)‖ / gap ι j := by
  simp [density, EuclideanSpace.norm_eq, Real.norm_eq_abs, dotProduct, sq]

variable {A : Matrix ι ι ℝ} {D p : ι → ℝ} {z : ℝ} {j : ℕ}

theorem Polarized.nonneg (h : Polarized A p z j D) (hj : j < Fintype.card ι) :
    0 ≤ energy A p z j ∧ 0 ≤ sigma A j := by
  obtain ⟨P, Q, _, hP, hQ, hs, _, _⟩ := h.representation
  constructor
  · rw [energy, ← tensor_form h.symmetric, ← hs]
    exact div_nonneg (form_nonneg (hP.add hQ) p) (abs_nonneg _)
  · apply nonneg_of_mul_nonneg_right _ (zero_lt_one.trans_le (gap_ge_one hj))
    rw [← tensor_trace h.symmetric, ← hs]
    exact (hP.add hQ).trace_nonneg

omit [DecidableEq ι] in
theorem density_nonneg (D : ι → ℝ) (hj : j < Fintype.card ι) : 0 ≤ density D j :=
  div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (gap_ge_one hj))

/-- Pointwise divergence bound with explicit constant j²/(n-j) for
the square of the normalized error. -/
theorem Polarized.pointwise (h : Polarized A p z j D) (hj : j < Fintype.card ι)
    (hz : z ≠ 0) :
    |z| * density D j ^ 2 ≤ energy A p z j * (((j : ℝ) ^ 2 / gap ι j) * sigma A j) := by
  have hd := zero_lt_one.trans_le (gap_ge_one hj)
  have hz' := abs_pos.mpr hz
  have hnn : 0 ≤ D ⬝ᵥ D := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [density, div_pow, Real.sq_sqrt hnn, energy]
  obtain ⟨P, Q, r, hP, hQ, hs, hr, hD⟩ := h.representation
  have hp := polarized_bound h.symmetric hP hQ hs hr p
  rw [hD, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    div_pow, ← sq_abs z]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (j : ℝ))]

/-- Absorb a positive compact lower bound for |Z| into the coefficient. -/
noncomputable def coefficient (ι : Type*) [Fintype ι] (j : ℕ) (c : ℝ) :=
  ((j : ℝ) ^ 2 / gap ι j) / c

theorem Polarized.weighted (h : Polarized A p z j D) (hj : j < Fintype.card ι)
    {L c : ℝ} (hc : 0 < c) (hz : z ≠ 0) (hL : L*c ≤ |z|) :
    L * density D j ^ 2 ≤ energy A p z j * (coefficient ι j c * sigma A j) := by
  rw [coefficient, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hc, mul_right_comm L]
  exact (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans (h.pointwise hj hz)

section Compact

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [DecidableEq ι] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_density {D : X → ι → ℝ} (hD : Continuous D) (j : ℕ) :
    Continuous (fun x => density (D x) j) := by
  exact (hD.dotProduct hD).sqrt.div_const _

/-- The divergence hypothesis of integralDescent on a compact set.
The bounds ha and hb are respectively the uniform top-energy bound
at this order and the uniform mass bound for σ_j. The assumption h
supplies the polarized identity and positivity, not an error estimate. -/
theorem divergence_compact [T2Space X]
    (A : ℕ → X → Matrix ι ι ℝ) (p D : ℕ → X → ι → ℝ)
    (Z : ℕ → X → ℝ) (j : ℕ) (hj : j < Fintype.card ι)
    {K : Set X} (hK : IsCompact K) (hm : MeasurableSet K) (hne : K.Nonempty)
    (haC : ∀ m, Continuous (A m)) (hpC : ∀ m, Continuous (p m)) (hDC : ∀ m, Continuous (D m))
    (hzC : ∀ m, Continuous (Z m)) (hz : ∀ m x, Z m x < 0) (hanti : Antitone Z)
    (h : ∀ m x, Polarized (A m x) (p m x) (Z m x) j (D m x))
    {C₁ C₂ : ℝ}
    (ha : ∀ m, (∫ x in K, energy (A m x) (p m x) (Z m x) j ∂μ) ≤ C₁)
    (hb : ∀ m, (∫ x in K, sigma (A m x) j ∂μ) ≤ C₂) :
    ProductBound 1 (μ.restrict K) (fun L m => {x | -L ≤ Z m x})
      (fun m x => energy (A m x) (p m x) (Z m x) j)
      (fun m x => density (D m x) j) := by
  obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn hne (hzC 0).continuousOn
  let c := min (-(Z 0 y)) 1
  have hc : 0 < c := lt_min (neg_pos.mpr (hz 0 y)) zero_lt_one
  let M := coefficient ι j c
  have hM : 0 ≤ M := div_nonneg (div_nonneg (sq_nonneg _)
      (zero_le_one.trans (gap_ge_one hj))) hc.le
  refine ⟨max 1 (max C₁ (M*C₂)), le_max_left _ _, ?_⟩
  intro m
  refine ⟨fun x => M * sigma (A m x) j,
    (continuous_energy (haC m) (hpC m) (hzC m) (fun x => (hz m x).ne) _).continuousOn.integrableOn_compact hK,
    (continuous_const.mul ((MatrixPart.continuous_sigma j).comp
      (haC m))).continuousOn.integrableOn_compact hK,
    (continuous_density (hDC m) j).continuousOn.integrableOn_compact hK,
    Eventually.of_forall (fun x => ((h m x).nonneg hj).1),
    Eventually.of_forall (fun x => mul_nonneg hM ((h m x).nonneg hj).2),
    Eventually.of_forall (fun x => density_nonneg _ hj),
    (ha m).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_, ?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hb m) hM).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · filter_upwards [ae_restrict_mem hm] with x hx
    have hlevel : 1 * c ≤ |Z m x| := by
      rw [one_mul]
      exact (min_le_left _ _).trans ((neg_le_neg ((hanti (Nat.zero_le m) x).trans
        (hy hx))).trans (neg_le_abs _))
    rw [pow_one]
    simpa only [one_mul] using (h m x).weighted hj hc (hz m x).ne hlevel
  · intro L hL
    refine Eventually.of_forall (fun x hnot => ?_)
    have hx : Z m x < -L := lt_of_not_ge hnot
    rw [pow_one]
    apply (h m x).weighted hj hc (hz m x).ne
    exact (mul_le_of_le_one_right (zero_le_one.trans hL) (min_le_right _ _)).trans
      (by linarith only [hx, neg_le_abs (Z m x)])

end Compact

section Fields
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {r : X → ℝ} {B H P Q : ι → ι → X → ℝ}

/-- Column divergence in the directions e. For Euclidean space take
e i = EuclideanSpace.single i 1. -/
noncomputable def columnDiv (e : ι → X) (F : ι → ι → X → ℝ) (x : X) (l : ι) :=
  ∑ i, fderiv ℝ (F i l) x (e i)

omit [Fintype ι] [DecidableEq ι] in
theorem differentiate_entry {h p q : X → ℝ}
    (hh : DifferentiableAt ℝ h x) (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) (hr : DifferentiableAt ℝ r x)
    (v : X) (j : ℕ) :
    fderiv ℝ (fun y => (j : ℝ)/2 * (h y - (1+(1-r y)^2)*p y - (1+r y^2)*q y)) x v =
    (j : ℝ)/2 * (fderiv ℝ h x v - (1+(1-r x)^2)*fderiv ℝ p x v -
      (1+r x^2)*fderiv ℝ q x v) +
    j * ((1-r x)*p x-r x*q x) * fderiv ℝ r x v := by
  have ha := (((hr.hasFDerivAt.const_sub 1).pow 2).const_add 1).mul hp.hasFDerivAt
  have hb := ((hr.hasFDerivAt.pow 2).const_add 1).mul hq.hasFDerivAt
  have hd := (((hh.hasFDerivAt.sub ha).sub hb).const_mul ((j : ℝ)/2)).fderiv
  exact (congrArg (fun F : X →L[ℝ] ℝ => F v) hd).trans (by
    simp
    ring)

omit [DecidableEq ι] in
theorem columnDiv_eq (e : ι → X)
    (hH : ∀ i l, DifferentiableAt ℝ (H i l) x)
    (hP : ∀ i l, DifferentiableAt ℝ (P i l) x)
    (hQ : ∀ i l, DifferentiableAt ℝ (Q i l) x)
    (hH0 : columnDiv e H x = 0) (hP0 : columnDiv e P x = 0) (hQ0 : columnDiv e Q x = 0)
    (hr : DifferentiableAt ℝ r x) (hr' : ∀ i, fderiv ℝ r x (e i) = p i / z)
    (hB : ∀ i l y, B i l y = (j : ℝ)/2 * (H i l y -
      (1+(1-r y)^2)*P i l y - (1+r y^2)*Q i l y)) (l : ι) :
    columnDiv e B x l =
    ((j : ℝ)/z) * ((1-r x)*(∑ i, P i l x * p i) - r x*(∑ i, Q i l x * p i)) := by
  have hd (i : ι) : fderiv ℝ (B i l) x (e i) =
      (j : ℝ)/2 * (fderiv ℝ (H i l) x (e i) -
        (1+(1-r x)^2)*fderiv ℝ (P i l) x (e i) - (1+r x^2)*fderiv ℝ (Q i l) x (e i)) +
      ((j : ℝ)/z) * ((1-r x)*(P i l x * p i) - r x*(Q i l x * p i)) := by
    rw [funext (hB i l), differentiate_entry (hH i l) (hP i l) (hQ i l) hr, hr' i]
    ring
  unfold columnDiv
  simp_rw [hd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hh : (∑ i, fderiv ℝ (H i l) x (e i)) = 0 := congrFun hH0 l
  have hp : (∑ i, fderiv ℝ (P i l) x (e i)) = 0 := congrFun hP0 l
  have hq : (∑ i, fderiv ℝ (Q i l) x (e i)) = 0 := congrFun hQ0 l
  rw [hh, hp, hq]
  ring

/-- Derive the divergence representation from the mixed tensor decomposition,
the three divergence-free identities and the derivative of the quotient. -/
theorem polarized_of_fields (e : ι → X)
    (hH : ∀ i l, DifferentiableAt ℝ (H i l) x)
    (hP : ∀ i l, DifferentiableAt ℝ (P i l) x)
    (hQ : ∀ i l, DifferentiableAt ℝ (Q i l) x)
    (hH0 : columnDiv e H x = 0) (hP0 : columnDiv e P x = 0) (hQ0 : columnDiv e Q x = 0)
    (hr : DifferentiableAt ℝ r x) (hr' : ∀ i, fderiv ℝ r x (e i) = p i / z)
    (hr0 : r x ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i l y, B i l y = (j : ℝ)/2 * (H i l y -
      (1+(1-r y)^2)*P i l y - (1+r y^2)*Q i l y))
    (hA : Aᵀ = A)
    (hp : (Matrix.of (fun i l => P i l x)).PosSemidef)
    (hq : (Matrix.of (fun i l => Q i l x)).PosSemidef)
    (hs : Matrix.of (fun i l => P i l x) + Matrix.of (fun i l => Q i l x) = tensor A j) :
    Polarized A p z j (columnDiv e B x) := by
  refine ⟨hA, _, _, _, hp, hq, hs, hr0, ?_⟩
  funext l
  rw [columnDiv_eq e hH hP hQ hH0 hP0 hQ0 hr hr' hB]
  have ps : (Matrix.of (fun i l => P i l x)).IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hp.isHermitian
  have qs : (Matrix.of (fun i l => Q i l x)).IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hq.isHermitian
  have ps' (i : ι) : P i l x = P l i x := ps.apply l i
  have qs' (i : ι) : Q i l x = Q l i x := qs.apply l i
  simp only [ps', qs', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply]

end Fields
end Hessian.Divergence
