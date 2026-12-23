import Stability

/-! Bounded zero-trace subsolutions for smooth compactly supported data. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)}

/-- A sufficiently convex quadratic dominates the density. Taking its
maximum with a multiple of the exhaustion preserves this domination on
the support of the datum and gives zero boundary values. -/
theorem existence_barrier (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (f : Point n → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ Ω) (hp : ∀ x, 0 ≤ f x) :
    ∃ b : Ω → ℝ, Continuous b ∧ Phi k (liftField b) ∧ ZeroTrace (liftField b) ∧
      (∀ x, b x ≤ 0) ∧ (∃ C : ℝ, ∀ x, -C ≤ b x) ∧
      (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) ≤ hessianMeasure k (liftField b) := by
  obtain ⟨hΩ,_,_,hb,r,hr,hrp,hrn,hrz⟩ := ho
  have C := (local_laws hk hkn hΩ).1.calculus hΩ
  obtain ⟨A,hA⟩ := hf.continuous.bddAbove_range_of_hasCompactSupport hc
  have hA₀ : 0 ≤ A := (hp 0).trans (hA (mem_range_self _))
  let a := A + 1
  have ha : 0 < a := by unfold a; positivity
  have hd (x : Ω) : f x.val ≤ (2*a)^k * (n.choose k : ℝ) := by
    have h₁ : 1 ≤ 2*a := by unfold a; linarith
    have h₂ : 1 ≤ (n.choose k : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hkn)
    calc
      f x.val ≤ A := hA (mem_range_self _)
      _ ≤ 2*a := by unfold a; linarith
      _ ≤ (2*a)^k := le_self_pow₀ h₁ (Nat.one_le_iff_ne_zero.mp hk)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₂
  obtain ⟨R,hR⟩ := hb.isCompact_closure.bddAbove_image Quadratic.smooth_sq.continuous.continuousOn
  let B := a * |R| + 1
  have hB : 0 < B := by unfold B; positivity
  let q := fun x : Ω => Quadratic.q a (-B) x.val
  have hq : Phi k (liftField q) := Quadratic.admissible hΩ ha.le _
  have hql (x : Ω) : -B ≤ q x :=
    le_add_of_nonneg_left (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have hqu (x : Ω) : q x ≤ 0 := by
    have hx : Quadratic.normSq x.val ≤ R := hR ⟨x.val,subset_closure x.property,rfl⟩
    unfold q Quadratic.q B
    linarith [mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) ha.le]
  have hK : IsCompact ((Subtype.val : Ω → Point n) ⁻¹' tsupport f) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right ht]
    exact hc.isCompact
  obtain ⟨t,htp,htr⟩ := BoundaryMass.choose_weight hr hrn hK
  let v := fun x => B*t * r x
  have hv : Phi k (liftField v) := by
    change Phi k (fun x : Ω => (↑(B*t * r x) : EReal))
    simpa only [liftField, EReal.coe_mul] using hrp.positive_multiple (mul_pos hB htp)
  have hstrict (x : Ω) (hx : x.val ∈ tsupport f) : liftField v x < liftField q x := by
    apply EReal.coe_lt_coe_iff.mpr
    refine lt_of_lt_of_le ?_ (hql x)
    unfold v
    linarith [mul_lt_mul_of_pos_left (htr x hx) hB]
  let b := fun x => max (q x) (v x)
  have he : liftField b = liftField q ⊔ liftField v := by
    funext x
    exact EReal.coe_strictMono.monotone.map_max
  have hn (x : Ω) : b x ≤ 0 :=
    max_le (hqu x) (mul_nonpos_of_nonneg_of_nonpos (mul_pos hB htp).le (hrn x).le)
  refine ⟨b, ((Quadratic.smooth a (-B)).continuous.comp continuous_subtype_val).max
    (continuous_const.mul hr), he.symm ▸ hq.maximum hv, ?_, hn,
    ⟨B,fun x => (hql x).trans (le_max_left _ _)⟩, ?_⟩
  · have hz : Tendsto r (cocompact Ω) (𝓝 0) :=
      EReal.tendsto_coe.mp (by rw [EReal.coe_zero]; exact hrz)
    have hzv : Tendsto v (cocompact Ω) (𝓝 0) := by
      simpa only [mul_zero] using hz.const_mul (B*t)
    unfold ZeroTrace
    rw [← EReal.coe_zero]
    exact EReal.tendsto_coe.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      hzv tendsto_const_nhds (fun _ => le_max_right _ _) hn)
  · rw [he]
    refine le_trans ?_ (strictRestriction hq hv (C.localEq hq hv))
    have hm := measurableSet_lt hv.upper.measurable hq.upper.measurable
    rw [Quadratic.measure_eq hΩ C.graph ha.le (-B), Measure.restrict_smul,
      ← withDensity_const, ← withDensity_indicator hm]
    apply withDensity_mono
    refine Eventually.of_forall fun x => ?_
    by_cases hx : liftField v x < liftField q x
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hd x)
    · simp only [image_eq_zero_of_notMem_tsupport (mt (hstrict x) hx), ENNReal.ofReal_zero]
      exact zero_le

end Hessian.Verified
