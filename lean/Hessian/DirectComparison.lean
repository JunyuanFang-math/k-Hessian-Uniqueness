import Hessian.EstLocal

/-! Corollary 1.2 and uniqueness for every order 1 ≤ k ≤ n, with
the maximum inequality as the sole remaining analytic input. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified

variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

private theorem comparison_step (C : Calculus k Ω (hessianMeasure k))
    (Q : StrictTest k Ω (hessianMeasure k))
    (hmax : ∀ {a b : FieldOn Ω} {ν : Measure Ω}, Phi k a → Phi k b →
      ν ≤ hessianMeasure k a → ν ≤ hessianMeasure k b → ν ≤ hessianMeasure k (a ⊔ b))
    (hu : Phi k u) (hv : Phi k v) (hm : hessianMeasure k v ≤ hessianMeasure k u)
    (hK : ∀ (q : Ω → ℝ), (∀ x, q x ≤ -1) → ∀ t : ℝ, 0 < t →
      Phi k (perturb u t q) → ∃ K : Set Ω, {x | v x < perturb u t q x} ⊆ K ∧
        hessianMeasure k v K ≠ ∞ ∧
        hessianMeasure k (perturb u t q ⊔ v) K ≤ hessianMeasure k v K) :
    u ≤ v := by
  obtain ⟨q,hq,hqn,c,hc,hdom⟩ := Q
  let w := fun i => perturb u (stepSize i) q
  have step (i : ℕ) : ∀ᵐ x ∂dx Ω, w i x ≤ v x := by
    let t := stepSize i
    have ht : 0 < t := stepSize_pos _
    obtain ⟨hw,hadd⟩ := C.addTest hu hq t ht
    obtain ⟨K,hsub,hfin,hbal⟩ := hK q hqn t ht hw
    let d := ENNReal.ofReal t ^ k * c
    have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero k (ENNReal.ofReal_pos.mpr ht).ne') hc
    have hs : hessianMeasure k u + d • dx Ω ≤ hessianMeasure k (w i) := by
      apply le_trans _ hadd
      unfold d
      rw [← smul_smul]
      apply add_le_add_right
      apply Measure.le_iff.mpr
      intro E _
      rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_right (Measure.le_iff'.mp hdom E) _
    have h := hmax hw hv (hm.trans ((Measure.le_add_right le_rfl).trans hs)) le_rfl
    let E := {x | v x < w i x}
    have he : MeasurableSet E := measurableSet_lt hv.upper.measurable hw.upper.measurable
    have extra : hessianMeasure k v E + d * dx Ω E ≤ hessianMeasure k (w i ⊔ v) E := by
      rw [C.localEq hw hv E he Subset.rfl]
      exact (add_le_add_left (Measure.le_iff'.mp hm E) _).trans (Measure.le_iff'.mp hs E)
    have gain := (gain_on_subset h he hsub extra).trans hbal
    have null : dx Ω E = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero hd
      (nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left hfin
        (gain.trans_eq (add_zero _).symm)))
    exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun _ hx => le_of_not_gt hx
  have hlim (x : Ω) : Tendsto (fun i => w i x) atTop (𝓝 (u x)) := by
    change Tendsto (fun i => u x + (↑(stepSize i * q x) : EReal)) atTop (𝓝 (u x))
    generalize he : u x = b
    cases b using EReal.rec with
    | bot => simp
    | top => exact (hu.noTop x he).elim
    | coe y =>
      simp only [← EReal.coe_add]
      apply EReal.tendsto_coe.mpr
      have h0 : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h0.mul_const (q x)).const_add y
  exact C.reps hu hv ((ae_all_iff.mpr step).mono fun x hx =>
    le_of_tendsto (hlim x) (Eventually.of_forall hx))

/-- Corollary 1.2. The strict perturbation changes the maximum only
on a compact subset. The integration identity applies on that subset. -/
theorem compare_from_max (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hmax : ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v →
      ν ≤ hessianMeasure k u → ν ≤ hessianMeasure k v → ν ≤ hessianMeasure k (u ⊔ v))
    (hu : Phi k u) (hv : Phi k v) (hc : CollarOrder u v)
    (hm : hessianMeasure k v ≤ hessianMeasure k u) : u ≤ v := by
  have C := (local_laws hk hkn ho).1.calculus ho
  let _ := (C.graph hv).radon.1
  refine comparison_step C (Quadratic.tests ho hb hkn C).1 hmax hu hv hm ?_
  intro q hq t ht hw
  obtain ⟨K,hK,bound⟩ := mem_cocompact.mp (hc t ht)
  have hle (x : Ω) (hx : x ∉ K) : perturb u t q x ≤ v x := by
    have hlin : t + t * q x ≤ 0 := by nlinarith [hq x]
    calc
      perturb u t q x ≤ (v x + ↑t) + ↑(t * q x) := add_le_add_left (bound hx) _
      _ ≤ v x := by
        rw [add_assoc, ← EReal.coe_add]
        exact (add_le_add_right (EReal.coe_nonpos.mpr hlin) _).trans_eq (add_zero _)
  exact ⟨K,fun x hx => Classical.byContradiction fun hn => (hle x hn).not_gt hx,
    hK.measure_lt_top.ne,(C.balance (hw.maximum hv) hv K hK
      (fun x hx => sup_eq_right.mpr (hle x hx))).le⟩

private theorem sign_from_max (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hmax : ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v →
      ν ≤ hessianMeasure k u → ν ≤ hessianMeasure k v → ν ≤ hessianMeasure k (u ⊔ v))
    (hu : BoundaryClass k (hessianMeasure k) u) : u ≤ 0 := by
  let _ := ho.1.locallyCompactSpace
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  obtain ⟨ha,f,hf,hl,_⟩ := hu
  have h0 : Phi k (0 : FieldOn Ω) ∧ hessianMeasure k (0 : FieldOn Ω) = 0 := by
    have hz := (Homogeneity.laws ho.1 C hk).constant 0
    have hz' : constantField Ω 0 = 0 := by ext x; simp [constantField]
    rw [hz'] at hz
    exact hz
  have hnf (i : ℕ) : f i ≤ 0 :=
    compare_from_max hk hkn ho.1 ho.2.2.2.1 hmax (hf i).1 h0.1
      (zeroTrace_collar (hf i).2.1 (tendsto_const_nhds (x := (0:EReal)))) (by rw [h0.2]; exact bot_le)
  apply C.reps ha h0.1
  obtain ⟨K,hK,hcov⟩ := isSigmaCompact_univ (X := Ω)
  rw [← Measure.restrict_univ (μ := dx Ω),← hcov,ae_restrict_iUnion_iff]
  intro j
  have h : (∫⁻ x in K j, ENNReal.ofReal (u x).toReal ∂dx Ω) ≤ 0 := by
    apply ge_of_tendsto (hl _ (hK j))
    refine Eventually.of_forall fun i => lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
    have hle := EReal.toReal_nonpos (hnf i x)
    linarith [neg_le_abs ((f i x).toReal - (u x).toReal)]
  have he := (lintegral_eq_zero_iff ha.upper.measurable.ereal_toReal.ennreal_ofReal).mp
    (nonpos_iff_eq_zero.mp h)
  filter_upwards [he,ae_restrict_of_ae (C.graph ha).finiteAE] with x hx hfin
  have hx' := ENNReal.ofReal_eq_zero.mp hx
  exact (EReal.coe_toReal (ha.noTop x) hfin).symm.le.trans (EReal.coe_nonpos.mpr hx')

/-- The same perturbation works for the weak boundary condition (1.3).
Here the order of total masses replaces the compact perturbation identity. -/
theorem weak_order_from_max (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hmax : ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v →
      ν ≤ hessianMeasure k u → ν ≤ hessianMeasure k v → ν ≤ hessianMeasure k (u ⊔ v))
    (hu : Phi k u) (hu0 : u ≤ 0) (hv : BoundaryClass k (hessianMeasure k) v)
    (hm : hessianMeasure k v ≤ hessianMeasure k u) : u ≤ v := by
  obtain ⟨L,W⟩ := local_laws hk hkn ho.1
  have C := L.calculus ho.1
  let _ := boundary_finite C hv
  have hv0 := sign_from_max hk hkn ho hmax hv
  refine comparison_step C (Quadratic.tests ho.1 ho.2.2.2.1 hkn C).1 hmax hu hv.1 hm ?_
  intro q hq t ht hw
  have hw0 : perturb u t q ≤ 0 := by
    intro x
    have htz : t * q x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith [hq x])
    exact (add_le_add (hu0 x) (EReal.coe_nonpos.mpr htz)).trans_eq (add_zero _)
  exact ⟨univ,subset_univ _,measure_ne_top _ _,
    (Boundary.order C ho hk W hv (hw.maximum hv.1) le_sup_right (sup_le hw0 hv0)).2⟩

/-- The uniqueness assertion of Theorem 1.3 follows from Theorem 1.1. -/
theorem unique_from_max (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hmax : ∀ {u v : FieldOn Ω} {ν : Measure Ω}, Phi k u → Phi k v →
      ν ≤ hessianMeasure k u → ν ≤ hessianMeasure k v → ν ≤ hessianMeasure k (u ⊔ v))
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : BoundaryClass k (hessianMeasure k) v)
    (he : hessianMeasure k u = hessianMeasure k v) : u = v :=
  le_antisymm (weak_order_from_max hk hkn ho hmax hu.1 (sign_from_max hk hkn ho hmax hu) hv he.ge)
    (weak_order_from_max hk hkn ho hmax hv.1 (sign_from_max hk hkn ho hmax hv) hu he.le)

end Hessian.Verified
