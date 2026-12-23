import SectionFiveBounds
import SectionFiveSign

/-! Corollary 5.4. The auxiliary function solves the problem with Lebesgue
measure as datum, so no mass bound on the exhaustion in (5.1) is needed. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

private def dilate (v : FieldOn Ω) (i : ℕ) : FieldOn Ω :=
  fun x => (↑((i:ℝ) + 1) : EReal) * v x

variable (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
include hk hkn ho

/-- Equation (5.14), including the zero solution. -/
theorem capacity_limit_all (hu : BoundaryClass k (hessianMeasure k) u) :
    Tendsto (scaledCap k (hessianMeasure k) u) (𝓝[>] 0) (𝓝 (hessianMeasure k u univ)) := by
  rcases negative_or_zero hk hkn ho hu.1 (boundary_nonpositive hk hkn ho hu) with h | rfl
  · exact capacity_limit_of_negative hk hkn ho hu h
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have hz := (Homogeneity.laws ho.1 C hk).constant 0
  have e : constantField Ω 0 = 0 := by funext; simp [constantField]
  rw [e] at hz
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have upper := (capacity_bounds hk hkn ho hu ht).2
  exact le_antisymm (by rw [hz.2, zero_apply]; exact zero_le) upper

/-- Theorem 1.3(ii) applied to dx, followed by the strong maximum principle. -/
theorem negative_solution_dx :
    ∃ v : FieldOn Ω, BoundaryClass k (hessianMeasure k) v ∧
      hessianMeasure k v = dx Ω ∧ ∀ x, v x < 0 := by
  let _ := stability_volume_finite ho
  obtain ⟨v, ⟨hv,he⟩, -⟩ := theorem_1_3_ii hk hkn ho (dx Ω)
  refine ⟨v, hv, he, ?_⟩
  rcases negative_or_zero hk hkn ho hv.1 (boundary_nonpositive hk hkn ho hv) with h | rfl
  · exact h
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have hz := (Homogeneity.laws ho.1 C hk).constant 0
  have e : constantField Ω 0 = 0 := by funext; simp [constantField]
  rw [e, he] at hz
  have h := (measurePreserving_subtype_coe (μa := volume) ho.1.measurableSet).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,Measure.restrict_apply_univ] at h
  have hpos : 0 < dx Ω univ := h.symm ▸ ho.1.measure_pos volume ho.2.2.1
  rw [hz.2, zero_apply] at hpos
  exact (lt_irrefl _ hpos).elim

/-- The sequence wᵢ = max(u, (i+1)v) converges locally in L¹.
The representative of v is finite almost everywhere, which suffices here. -/
private theorem max_dilates_limit (hu : Phi k u) (hu0 : u ≤ 0)
    (hv : Phi k v) (hneg : ∀ x, v x < 0) :
    LocalL1 (dx Ω) (fun i => u ⊔ dilate v i) u := by
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  intro K hK
  let F := fun i x => ENNReal.ofReal |((u ⊔ dilate v i) x).toReal - (u x).toReal|
  have hm : ∀ i, Measurable (F i) := by
    intro i
    have hd : Phi k (dilate v i) := hv.positive_multiple (by positivity : 0 < (i:ℝ)+1)
    exact (((hu.maximum hd).upper.measurable.ereal_toReal.sub
      hu.upper.measurable.ereal_toReal).norm).ennreal_ofReal
  have hfin := (C.graph hu).finiteAE.and (C.graph hv).finiteAE
  have hlim : Tendsto (fun i => ∫⁻ x in K, F i x ∂dx Ω) atTop
      (𝓝 (∫⁻ _ in K, (0 : ℝ≥0∞) ∂dx Ω)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal |(u x).toReal|) hm _
      ((C.graph hu).integrable K hK).integrable.abs.lintegral_lt_top.ne
    · filter_upwards [ae_restrict_of_ae hfin] with x hx
      have ht : Tendsto (fun i : ℕ => (i+1:ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have hn : (v x).toReal < 0 := by
        rw [← EReal.coe_neg', EReal.coe_toReal (hv.noTop x) hx.2]
        exact hneg x
      apply tendsto_const_nhds.congr'
      filter_upwards [(ht.atTop_mul_const_of_neg hn).eventually
        (eventually_le_atBot (u x).toReal)] with i hi
      have hle := EReal.coe_le_coe hi
      rw [EReal.coe_mul, EReal.coe_toReal (hu.noTop x) hx.1, EReal.coe_toReal (hv.noTop x) hx.2] at hle
      have he : (u ⊔ dilate v i) x = u x := sup_eq_left.mpr hle
      simp only [F, he, sub_self, abs_zero, ENNReal.ofReal_zero]
    · intro i
      filter_upwards [ae_restrict_of_ae hfin] with x hx
      have he : dilate v i x = (↑(((i:ℝ)+1) * (v x).toReal) : EReal) := by
        rw [EReal.coe_mul, EReal.coe_toReal (hv.noTop x) hx.2]; rfl
      simp only [F, Pi.sup_apply, he, real_sup_lift (hu.noTop x) hx.1]
      apply ENNReal.ofReal_le_ofReal
      have h := EReal.toReal_nonpos (hu0 x)
      have h' : (i+1:ℝ)*(v x).toReal ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (EReal.toReal_nonpos (hneg x).le)
      rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)), abs_of_nonpos h]
      linarith [max_le h h']
  simpa [F] using hlim

/-- Apply (5.14) only to the auxiliary functions, then use closure under
local L¹ convergence with uniformly bounded total masses. -/
theorem capacity_converse_all (hu : Phi k u) (hu0 : u ≤ 0)
    (h : liminf (scaledCap k (hessianMeasure k) u) (𝓝[>] 0) < ∞) :
    BoundaryClass k (hessianMeasure k) u := by
  obtain ⟨v, hv, -, hneg⟩ := negative_solution_dx hk hkn ho
  let C := (local_laws hk hkn ho.1).1.calculus ho.1
  let B := boundary_laws_all hk hkn ho
  have hw (i : ℕ) : BoundaryClass k (hessianMeasure k) (u ⊔ dilate v i) := by
    have hi : BoundaryClass k (hessianMeasure k) (dilate v i) :=
      boundary_scale hk hkn ho hv (by positivity : 0 < (i:ℝ)+1)
    exact (B.upward hi (hu.maximum hi.1) le_sup_right (sup_le hu0 (B.sign hi))).1
  refine boundary_closed C B ho hw hu hu0 (max_dilates_limit hk hkn ho hu hu0 hv.1 hneg)
    ⟨_, h.ne, ?_⟩
  intro i
  rw [← (capacity_limit_all hk hkn ho (hw i)).liminf_eq]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun t => mul_le_mul_right
    (capacity_mono (fun x hx => lt_of_le_of_lt (le_sup_left : u x ≤ (u ⊔ dilate v i) x) hx)) _

/-- Corollary 5.4, with (5.13) and (5.14) for the same nonpositive representative. -/
theorem corollary_5_4 (hu : PaperPhi k u) (hu0 : u ≤ 0) :
    (BoundaryClass k (hessianMeasure k) u ↔
      liminf (scaledCap k (hessianMeasure k) u) (𝓝[>] 0) < ∞) ∧
    (BoundaryClass k (hessianMeasure k) u →
      Tendsto (scaledCap k (hessianMeasure k) u) (𝓝[>] 0) (𝓝 (hessianMeasure k u univ))) := by
  refine ⟨⟨?_, capacity_converse_all hk hkn ho ((paperPhi_iff hk hkn ho.1).mp hu) hu0⟩,
    capacity_limit_all hk hkn ho⟩
  intro h
  let _ := boundary_finite ((local_laws hk hkn ho.1).1.calculus ho.1) h
  rw [(capacity_limit_all hk hkn ho h).liminf_eq]
  exact measure_lt_top _ _

end Hessian.Verified
