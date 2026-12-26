import Hessian.Maximum
import Hessian.Dirichlet
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! Section 4 of the manuscript. Indices start at zero in Lean, so
multiplier i is t_{i+1} in the paper. This file gives the reduction using a tangent witness. The domain
argument derives the tangent alternatives directly. -/

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hessian.Rescaling

noncomputable def multiplier (i : ℕ) : ℝ :=
  ((i+1 : ℕ) : ℝ) / (((i+1 : ℕ) : ℝ) + 1)

theorem multiplier_range (i : ℕ) : multiplier i ∈ Set.Ioo (0:ℝ) 1 := by
  unfold multiplier
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_one _)⟩

theorem multiplier_limit : Tendsto multiplier atTop (𝓝 1) :=
  (tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)

theorem multiplier_strict : StrictMono multiplier := by
  intro i j hij
  unfold multiplier
  refine (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h : ((i+1 : ℕ) : ℝ) < ((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hij 1
  linarith

/-- Quantitative estimate (4.10). The set on which the inequality fails
has at most one member, even if the normalized sum diverges. -/
theorem sharp_density {k : ℕ} {t f : ℕ → ℝ} {a b : ℝ}
    (ht : Function.Injective t) (h : TangentData k t f a b) :
    Set.Subsingleton {i | f i < min a (t i ^ k * b)} := by
  cases h with
  | away B pos locality =>
    intro i hi
    exact False.elim (not_lt_of_ge (le_of_mul_le_mul_right (locality i) pos) hi)
  | proportional B c pos hc pair maximum =>
    intro i hi
    have hp := mul_right_cancel₀ pos.ne' pair
    apply False.elim
    change f i < min a (t i ^ k * b) at hi
    apply hi.not_ge
    rw [mul_right_cancel₀ pos.ne' (maximum i)]
    rcases le_total c (t i) with hct | htc
    · rw [min_eq_left hct, ← hp]
      exact min_le_left _ _
    · rw [min_eq_right htc]
      exact min_le_right _ _
  | divergent B θ m n pos hs hq right left =>
    have tie (i : ℕ) (hi : f i < min a (t i ^ k * b)) : θ = t i * (1 - θ) := by
      by_contra hne
      rcases separation hs hq hne with h | h
      · rw [mul_right_cancel₀ pos.ne' (right i h)] at hi
        exact (min_le_right _ _).not_gt hi
      · rw [mul_right_cancel₀ pos.ne' (left i h)] at hi
        exact (min_le_left _ _).not_gt hi
    intro i hi j hj
    have hi' := tie i hi
    have hne : 1 - θ ≠ 0 := by
      intro he
      rw [he, mul_zero] at hi'
      linarith
    exact ht (mul_right_cancel₀ hne (hi'.symm.trans (tie j hj)))

/-- The witness version retains the original densities a and b, rather
than replacing them by existentially quantified constants. -/
theorem TangentWitness.sharp {dim k : ℕ} {f : ℕ → ℝ}
    (W : TangentWitness dim k multiplier f) :
    Set.Subsingleton {i | f i < min W.a (multiplier i ^ k * W.b)} := by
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
  apply sharp_density multiplier_strict.injective
  refine tangent_data_of_limits W.centeredU W.centeredV hβ
    (zero_le_one.trans W.ha) (zero_le_one.trans W.hb)
    (fun i => (multiplier_range i).1) W.hf W.hm W.hn
    W.pairU W.pairV W.homogeneous W.shift W.identify ?_
  intro φ M N hφ hM hN
  obtain ⟨P, hbase, estimates⟩ := W.bounded φ M N hφ hM hN
  refine ⟨P, hbase, ?_⟩
  intro hc
  obtain ⟨D⟩ := estimates hc
  exact (D.inputs hc).of_ac W.vol W.absolute

/-- In particular the liminf is at least min(a,b), even when the
exceptional index depends on the pole. -/
theorem TangentWitness.sharp_liminf {dim k : ℕ} {f : ℕ → ℝ}
    (W : TangentWitness dim k multiplier f) :
    ENNReal.ofReal (min W.a W.b) ≤ liminf (fun i => ENNReal.ofReal (f i)) atTop := by
  obtain ⟨N, hN⟩ := W.sharp.finite.bddAbove
  have hn : Tendsto (fun i => min W.a (multiplier i ^ k * W.b)) atTop (𝓝 (min W.a W.b)) := by
    simpa using (tendsto_const_nhds (x := W.a)).min ((multiplier_limit.pow k).mul_const W.b)
  have hL := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn).liminf_eq
  refine hL.ge.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop N] with i hi
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt (fun he => (hN he).not_gt hi))

variable {X : Type*} [MeasurableSpace X]

/-- The maxima w_i converge in local L¹. Only local integrability of u,v
is used, with respect to the chosen sequence of local volume measures. -/
theorem maxima_limit {vol : ℕ → Measure X} {u v : X → ℝ}
    (hu : ∀ R, Integrable u (vol R)) (hv : ∀ R, Integrable v (vol R)) :
    LocalL1 vol (fun i x => max (u x) (multiplier i * v x))
      (fun x => max (u x) (v x)) := by
  have hu' : LocalL1 vol (fun _ => u) u :=
    ⟨fun R _ => hu R, hu, fun R => by simp⟩
  have hv' : LocalL1 vol (fun i x => multiplier i * v x) v := by
    refine ⟨fun R i => (hv R).const_mul (multiplier i), hv, ?_⟩
    intro R
    have he (i : ℕ) (x : X) : multiplier i * v x - v x = (multiplier i - 1) * v x := by ring
    simp only [he, abs_mul, integral_const_mul]
    simpa using (multiplier_limit.sub_const 1).abs.mul_const (∫ x, |v x| ∂vol R)
  exact hu'.maxima hv'

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

/-- Recover the common measure directly from the actual Radon–Nikodym
derivatives of the approximating measures. Their measurability and the
measure upper bounds for the densities are consequences of decomposition.
The two remaining inputs are the compact upper bound and the witnesses. -/
theorem recover_multipliers {dim k : ℕ} {ν μ : Measure X} [ν.InnerRegular]
    {𝒮 : Set X} (h𝒮 : MeasurableSet 𝒮) {ρ : ℕ → Measure X}
    (hupper : UpperOnCompacts ρ μ)
    (hw : ∀ᵐ x ∂ν.restrict 𝒮, Nonempty
      (TangentWitness dim k multiplier (fun i => ((ρ i).rnDeriv ν x).toReal))) :
    ν.restrict 𝒮 ≤ μ := by
  apply recover_on_poles h𝒮 hupper (fun i => (ρ i).rnDeriv ν)
    (fun i => (ρ i).measurable_rnDeriv ν) (fun i => (ρ i).withDensity_rnDeriv_le ν)
  filter_upwards [hw] with x hx
  obtain ⟨W⟩ := hx
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (min W.a W.b) := by
    simpa using ENNReal.ofReal_le_ofReal (le_min W.ha W.hb)
  exact (h.trans W.sharp_liminf).trans (liminf_le_liminf
    (Eventually.of_forall (fun i => ENNReal.ofReal_toReal_le)))

end Hessian.Rescaling

namespace Hessian
open Rescaling
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω} {u v : FieldOn Ω}

/-- The fields t_i v are extended-real valued, with the same poles as v. -/
noncomputable def multiplied (v : FieldOn Ω) (i : ℕ) : FieldOn Ω :=
  fun x => (multiplier i : EReal) * v x

private theorem real_sup (a b : ℝ) : ((a : EReal) ⊔ (b : EReal)).toReal = max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe]
  · rw [max_eq_left h, sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe]

/-- The conclusion of maxima_limit in the extended-real model of the
paper. The exceptional sets here are null for volume, not necessarily ν. -/
theorem localL1_multipliers (hu : Phi k u) (hv : Phi k v)
    (hf : ∀ᵐ x ∂dx Ω, u x ≠ ⊥ ∧ v x ≠ ⊥)
    (hi : ∀ K : Set Ω, IsCompact K →
      IntegrableOn (fun x => (u x).toReal) K (dx Ω) ∧
      IntegrableOn (fun x => (v x).toReal) K (dx Ω)) :
    Hessian.LocalL1 (dx Ω) (fun i => u ⊔ multiplied v i) (u ⊔ v) := by
  intro K hK
  have h := maxima_limit (vol := fun _ => (dx Ω).restrict K)
    (u := fun x => (u x).toReal) (v := fun x => (v x).toReal)
    (fun _ => (hi K hK).1) (fun _ => (hi K hK).2)
  have ht := ENNReal.tendsto_ofReal (h.conv 0)
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr (fun i => ?_)
  refine (ofReal_integral_eq_lintegral_ofReal (((h.seq 0 i).sub (h.lim 0)).abs)
    (Eventually.of_forall (fun _ => abs_nonneg _))).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := K) hf] with x hx
  have hm (i : ℕ) : ((u ⊔ multiplied v i) x).toReal =
      max (u x).toReal (multiplier i * (v x).toReal) := by
    rw [← real_sup, EReal.coe_mul, EReal.coe_toReal (hu.noTop x) hx.1,
      EReal.coe_toReal (hv.noTop x) hx.2]
    rfl
  have hs : ((u ⊔ v) x).toReal = max (u x).toReal (v x).toReal := by
    rw [← real_sup, EReal.coe_toReal (hu.noTop x) hx.1, EReal.coe_toReal (hv.noTop x) hx.2]
    rfl
  rw [hm, hs]
  rfl

private theorem positive_cancel {t : ℝ} (ht : 0 < t) (x : EReal) :
    (↑(t⁻¹) : EReal) * ((t : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul]

private theorem positive_strict {t : ℝ} (ht : 0 < t) :
    StrictMono (fun x : EReal => (t : EReal) * x) := by
  intro x y hxy
  apply lt_of_le_of_ne (mul_le_mul_of_nonneg_left hxy.le (EReal.coe_nonneg.mpr ht.le))
  intro h
  exact hxy.ne (by rw [← positive_cancel ht x, h, positive_cancel ht])

private theorem scaled_cone {t : ℝ} (ht : 0 < t) {A : Mat n}
    (ha : closedCone k (t • A)) : closedCone k A := by
  intro j hj hkj
  have he : sigma j (t • A) = t ^ j * sigma j A := by
    unfold sigma
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    change Matrix.det (t • (A.submatrix (fun i : s => i.val) (fun i : s => i.val))) = _
    rw [Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
  have h := ha j hj hkj
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos ht j)

/-- Closure under strictly positive multipliers follows from the viscosity
tests and homogeneity of each principal minor in the model. -/
theorem Phi.positive_multiple (hv : Phi k v) {t : ℝ} (ht : 0 < t) :
    Phi k (fun x => (t : EReal) * v x) := by
  have ht' := EReal.coe_pos.mpr ht
  have hs := positive_strict ht
  constructor
  · rw [upperSemicontinuous_iff_isOpen_preimage]
    intro y
    have he : (fun x => (t : EReal) * v x) ⁻¹' Set.Iio y =
        v ⁻¹' Set.Iio ((↑(t⁻¹) : EReal) * y) := by
      ext x
      change (t : EReal) * v x < y ↔ v x < (↑(t⁻¹) : EReal) * y
      rw [← (positive_strict (inv_pos.mpr ht)).lt_iff_lt]
      exact iff_of_eq (congrArg (· < (↑(t⁻¹) : EReal) * y) (positive_cancel ht (v x)))
    rw [he]
    exact upperSemicontinuous_iff_isOpen_preimage.mp hv.upper _
  · intro x he
    exact hv.noTop x (hs.injective (he.trans (EReal.mul_top_of_pos ht').symm))
  · intro U ho hU
    obtain ⟨x, hx, hvx⟩ := hv.proper U ho hU
    exact ⟨x, hx, fun he => hvx (hs.injective (he.trans (EReal.mul_bot_of_pos ht').symm))⟩
  · rintro x c p A hA ⟨he, hab⟩
    apply scaled_cone (inv_pos.mpr ht)
    apply hv.test x (t⁻¹ * c) (t⁻¹ • p) (t⁻¹ • A) (hA.smul _)
    constructor
    · rw [EReal.coe_mul, ← he, positive_cancel ht]
    · filter_upwards [hab] with y hy
      have h := mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr (inv_pos.mpr ht).le)
      rw [positive_cancel ht, ← EReal.coe_mul] at h
      refine h.trans_eq ?_
      apply congrArg (fun z : ℝ => (z : EReal))
      simp only [mul_add, ← mul_div_assoc, Finset.mul_sum, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The normalized tangent input fixes all three Radon–Nikodym
densities a, b and f_i. Its construction is an analytic obligation. -/
def MultiplierTangents (k : ℕ) (M : FieldOn Ω → Measure Ω)
    (u v : FieldOn Ω) (ν : Measure Ω) : Prop :=
  ∀ᵐ x ∂ν.restrict (poles u v), ∃ W : TangentWitness n k multiplier
      (fun i => ((M (u ⊔ multiplied v i)).rnDeriv ν x).toReal),
    W.a = ((M u).rnDeriv ν x).toReal ∧ W.b = ((M v).rnDeriv ν x).toReal

/-- Equation (4.10) for the Radon–Nikodym derivatives in the model. At
almost every common pole there is at most one exceptional multiplier. -/
theorem MultiplierTangents.sharp {ν : Measure Ω} (hw : MultiplierTangents k M u v ν) :
    ∀ᵐ x ∂ν.restrict (poles u v), Set.Subsingleton
      {i | ((M (u ⊔ multiplied v i)).rnDeriv ν x).toReal <
        min ((M u).rnDeriv ν x).toReal (multiplier i ^ k * ((M v).rnDeriv ν x).toReal)} := by
  filter_upwards [hw] with x hx
  obtain ⟨W, ha, hb⟩ := hx
  rw [← ha, ← hb]
  exact W.sharp

private theorem MultiplierTangents.witnesses {ν : Measure Ω}
    (hw : MultiplierTangents k M u v ν) :
    ∀ᵐ x ∂ν.restrict (poles u v), Nonempty (TangentWitness n k multiplier
      (fun i => ((M (u ⊔ multiplied v i)).rnDeriv ν x).toReal)) := by
  filter_upwards [hw] with x hx
  obtain ⟨W, _, _⟩ := hx
  exact ⟨W⟩

theorem multiplied_weak (C : Calculus k Ω M) (hu : Phi k u) (hv : Phi k v) :
    LocalWeak (fun i => M (u ⊔ multiplied v i)) (M (u ⊔ v)) :=
  C.continuity (v := fun i => u ⊔ multiplied v i)
    (fun i => hu.maximum (hv.positive_multiple (multiplier_range i).1))
    (hu.maximum hv) (localL1_multipliers hu hv
      ((C.graph hu).finiteAE.and (C.graph hv).finiteAE)
      (fun K hK => ⟨(C.graph hu).integrable K hK, (C.graph hv).integrable K hK⟩))

theorem dominated_regular (hΩ : IsOpen Ω) (C : Calculus k Ω M)
    (hu : Phi k u) {ν : Measure Ω} (a : ν ≤ M u) : ν.InnerRegular := by
  let _ := hΩ.locallyCompactSpace
  let _ := (C.graph hu).radon.1
  let _ : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hK => (Measure.le_iff'.mp a _).trans_lt hK.measure_lt_top⟩
  infer_instance

/-- Conditional Theorem 1.2 using (4.10) and the actual Radon–Nikodym
derivatives. Only the background calculus and tangent construction remain. -/
theorem maximum_multipliers (hΩ : IsOpen Ω) (C : Calculus k Ω M)
    (hu : Phi k u) (hv : Phi k v) {ν : Measure Ω} (a : ν ≤ M u) (b : ν ≤ M v)
    (hw : MultiplierTangents k M u v ν) :
    ν ≤ M (u ⊔ v) := by
  let _ := dominated_regular hΩ C hu a
  have hp : MeasurableSet (poles u v) :=
    (measurableSet_eq_fun hu.upper.measurable measurable_const).inter
      (measurableSet_eq_fun hv.upper.measurable measurable_const)
  apply glue hp (recover_multipliers hp (multiplied_weak C hu hv).1 hw.witnesses)
  refine finite_ties hu.upper.measurable hv.upper.measurable hu.noTop hv.noTop
    (C.continuity (fun i => hu.maximum (C.shift hv i).1)
      (hu.maximum hv) (C.approxShift hu hv)).1 ?_ ?_
  · intro i
    exact (Measure.restrict_mono_measure a _).trans
      (strictRestriction hu (C.shift hv i).1 (C.localEq hu (C.shift hv i).1))
  · intro i
    have h := strictRestriction (C.shift hv i).1 hu (C.localEq (C.shift hv i).1 hu)
    rw [(C.shift hv i).2, sup_comm] at h
    exact (Measure.restrict_mono_measure b _).trans h

/-- The same input for each pair provides the pole data needed by every
subsequent conditional theorem in the Dirichlet problem. -/
theorem poleConstruction_of_multipliers (hΩ : IsOpen Ω) (C : Calculus k Ω M)
    (hw : ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v →
      ν ≤ M u → ν ≤ M v → MultiplierTangents k M u v ν) :
    PoleConstruction k Ω M := by
  intro u v ν hu hv a b
  let ρ := fun i => M (u ⊔ multiplied v i)
  let D : PoleData k ν (M (u ⊔ v)) (poles u v) :=
    { t := multiplier
      range := multiplier_range
      converge := multiplier_limit
      ρ := ρ
      upper := (multiplied_weak C hu hv).1
      f := fun i x => ((ρ i).rnDeriv ν x).toReal
      meas := fun i => ((ρ i).measurable_rnDeriv ν).ennreal_toReal
      density := fun i =>
        (withDensity_mono (Eventually.of_forall (fun _ => ENNReal.ofReal_toReal_le))).trans
          ((ρ i).withDensity_rnDeriv_le ν)
      tangent := by
        filter_upwards [(hw hu hv a b).witnesses] with x hx
        obtain ⟨W⟩ := hx
        exact W.toTangent (fun i => (multiplier_range i).1) }
  exact ⟨dominated_regular hΩ C hu a, ⟨D⟩⟩

end Hessian
