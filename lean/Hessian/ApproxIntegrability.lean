import Hessian.Model

/-! Local integrability of the real representative from lower truncations.
Keeping the limit in the extended nonnegative reals detects poles before
we pass to the real representative. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

theorem integrable_of_local (hΩ : IsOpen Ω) (hu : Phi k u)
    (h : ∀ x : Ω, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ m : ℕ,
      (∫ y in V, |(max (↑(-(m:ℝ)) : EReal) (u y)).toReal| ∂dx Ω) ≤ C ∧
      IntegrableOn (fun y => |(max (↑(-(m:ℝ)) : EReal) (u y)).toReal|) V (dx Ω)) :
    (∀ᵐ x ∂dx Ω, u x ≠ ⊥) ∧
    (∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) := by
  let f := fun (m : ℕ) (x : Ω) => ENNReal.ofReal |(max (↑(-(m:ℝ)) : EReal) (u x)).toReal|
  let g := fun x => liminf (fun m => f m x) atTop
  have hf (m) : Measurable (f m) :=
    ((measurable_const.max hu.upper.measurable).ereal_toReal.norm).ennreal_ofReal
  have hg : Measurable g := Measurable.liminf hf
  have local_g : LocallyIntegrable g (dx Ω) := by
    intro x
    obtain ⟨V,hV,C,hC⟩ := h x
    refine ⟨V,hV,hg.aestronglyMeasurable,?_⟩
    have hbound (m) : (∫⁻ y in V, f m y ∂dx Ω) ≤ ENNReal.ofReal C := by
      unfold f
      rw [← ofReal_integral_eq_lintegral_ofReal (hC m).2
        (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hC m).1
    have hlt : (∫⁻ y in V, g y ∂dx Ω) < ∞ := by
      refine lt_of_le_of_lt ((lintegral_liminf_le hf).trans ?_) (ENNReal.ofReal_lt_top (r := C))
      exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq
        tendsto_const_nhds.liminf_eq
    simpa only [HasFiniteIntegral, eNorm_eq_self] using hlt
  have compact_g (K : Set Ω) (hK : IsCompact K) : (∫⁻ y in K, g y ∂dx Ω) ≠ ∞ := by
    have hi := (local_g.integrableOn_isCompact hK).2
    simpa only [HasFiniteIntegral, eNorm_eq_self] using hi.ne
  have pole (x : Ω) (hx : u x = ⊥) : g x = ∞ := by
    apply Tendsto.liminf_eq
    apply ENNReal.tendsto_nhds_top
    intro n
    filter_upwards [eventually_gt_atTop n] with m hm
    simp only [f, hx, max_eq_left bot_le, EReal.toReal_coe, abs_neg, Nat.abs_cast,
      ENNReal.ofReal_natCast, Nat.cast_lt]
    exact hm
  have finite (K : Set Ω) (hK : IsCompact K) : ∀ᵐ x ∂(dx Ω).restrict K, u x ≠ ⊥ := by
    filter_upwards [ae_lt_top hg (compact_g K hK)] with x hx
    exact fun hp => hx.ne (pole x hp)
  constructor
  · let _ := hΩ.locallyCompactSpace
    let E := CompactExhaustion.choice Ω
    have hall : ∀ᵐ x ∂dx Ω, ∀ i, x ∈ E i → u x ≠ ⊥ := ae_all_iff.mpr fun i =>
      (ae_restrict_iff' (E.isCompact i).measurableSet).mp (finite _ (E.isCompact i))
    filter_upwards [hall] with x hx
    obtain ⟨i,hi⟩ := E.exists_mem x
    exact hx i hi
  · intro K hK
    refine (integrable_toReal_of_lintegral_ne_top hg.aemeasurable
      (compact_g K hK)).mono' hu.upper.measurable.ereal_toReal.aestronglyMeasurable ?_
    filter_upwards [finite _ hK] with x hx
    have eq : g x = ENNReal.ofReal |(u x).toReal| := by
      apply Tendsto.liminf_eq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-(u x).toReal))]
          with m hm
      have ht : (↑(-(m:ℝ)) : EReal) ≤ u x :=
        (EReal.coe_le_coe_iff.mpr (neg_le.mp hm)).trans_eq (EReal.coe_toReal (hu.noTop x) hx)
      simp only [f, max_eq_right ht]
    simp only [eq, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _), le_refl]

end Hessian.Approx
