import Hessian.Capacity
import Hessian.Locality

/-! Ordered approximations for the first assertion of Lemma 5.1. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Hessian.BoundaryApprox
noncomputable section
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
  {u v : FieldOn Ω}

/-- The bounded functions with zero trace in the definition of the class. -/
def Valid (k : ℕ) (u : FieldOn Ω) : Prop :=
  Phi k u ∧ ZeroTrace u ∧ ∃ A : ℝ, ∀ x, (↑(-A) : EReal) ≤ u x ∧ u x ≤ ↑A

theorem shift_le (nv : v ≤ 0) (i : ℕ) (x : Ω) :
    shifted v i x ≤ (↑(-stepSize i) : EReal) := by
  simpa only [shifted, zero_add] using add_le_add_left (show v x ≤ (0 : EReal) from nv x) (↑(-stepSize i) : EReal)

/-- The maximum agrees with its first argument off a compact set. -/
theorem collar (hu : ZeroTrace u) (nv : v ≤ 0) (i : ℕ) :
    ∀ᶠ x in cocompact Ω, shifted v i x < u x := by
  have ht : (↑(-stepSize i) : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact neg_neg_of_pos (stepSize_pos i)
  filter_upwards [Tendsto.eventually_const_lt ht hu] with x hx
  exact (shift_le nv i x).trans_lt hx

theorem valid_max (C : Calculus k Ω M) (hu : Valid k u) (hv : Phi k v) (nv : v ≤ 0)
    (i : ℕ) : Valid k (u ⊔ shifted v i) := by
  refine ⟨hu.1.maximum (C.shift hv i).1, ?_, ?_⟩
  · refine Tendsto.congr' ?_ hu.2.1
    filter_upwards [collar hu.2.1 nv i] with x hx
    exact (sup_eq_left.mpr hx.le).symm
  · obtain ⟨A, hA⟩ := hu.2.2
    refine ⟨max A 0, fun x => ?_⟩
    have ha := le_max_left A (0 : ℝ)
    have hb := le_max_right A (0 : ℝ)
    refine ⟨(EReal.coe_le_coe (neg_le_neg ha)).trans ((hA x).1.trans le_sup_left),
      sup_le ((hA x).2.trans (EReal.coe_le_coe ha)) ?_⟩
    exact (shift_le nv i x).trans (EReal.coe_le_coe
      ((neg_nonpos.mpr (stepSize_pos i).le).trans hb))

/-- Balance on the compact set and strict locality on its complement
give equality of the total masses before passage to the limit. -/
theorem total (C : Calculus k Ω M) (hu : Phi k u) (zu : ZeroTrace u) (hv : Phi k v)
    (nv : v ≤ 0) (i : ℕ) : M (u ⊔ shifted v i) univ = M u univ := by
  obtain ⟨K, hK, ho⟩ := mem_cocompact.mp (collar zu nv i)
  have hs := (C.shift hv i).1
  have hi : M (u ⊔ shifted v i) K = M u K :=
    C.balance (hu.maximum hs) hu K hK fun _ hx => sup_eq_left.mpr (le_of_lt (ho hx))
  have he : M (u ⊔ shifted v i) Kᶜ = M u Kᶜ :=
    C.localEq hu hs Kᶜ hK.measurableSet.compl ho
  rw [← measure_add_measure_compl (μ := M u) hK.measurableSet,
    ← hi, ← he, measure_add_measure_compl hK.measurableSet]

private theorem estimate {a b c t : ℝ} (h : b ≤ c) (ht : 0 ≤ t) :
    |max a (c + -t) - c| ≤ |a-b| + t := by
  rw [abs_le]
  constructor
  · linarith [le_max_right a (c + -t), abs_nonneg (a-b)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_abs_self (a-b)]) (by linarith [abs_nonneg (a-b)])

/-- The error in the maximum is bounded by the original approximation
error plus the constant shift on each compact set. -/
theorem convergence (C : Calculus k Ω M) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hv : Phi k v) (ord : u ≤ v) {f : ℕ → FieldOn Ω}
    (hf : ∀ i, Phi k (f i)) (hl : LocalL1 (dx Ω) f u) :
    LocalL1 (dx Ω) (fun i => f i ⊔ shifted v i) v := by
  let _ := Locality.finite_dx hΩ
  intro K hK
  have hst : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := ENNReal.Tendsto.mul_const (b := dx Ω K) (ENNReal.tendsto_ofReal hst)
    (.inr hK.measure_lt_top.ne)
  have ht := (hl K hK).add hs
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun i => ?_)
  dsimp only
  rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (C.graph hu).finiteAE,
    ae_restrict_of_ae (C.graph hv).finiteAE, ae_restrict_of_ae (C.graph (hf i)).finiteAE]
    with x hx hy hz
  have hshift : shifted v i x = ↑((v x).toReal + -stepSize i) := by
    rw [EReal.coe_add, EReal.coe_toReal (hv.noTop x) hy]
    rfl
  rw [Pi.sup_apply, hshift, real_sup_lift ((hf i).noTop x) hz,
    ← ENNReal.ofReal_add (abs_nonneg _) (stepSize_pos i).le]
  exact ENNReal.ofReal_le_ofReal (estimate
    (EReal.toReal_le_toReal (ord x) hx (hv.noTop x)) (stepSize_pos i).le)

/-- The ordered approximating sequences in Lemma 5.1. -/
theorem pair (C : Calculus k Ω M) (hΩ : IsOpen Ω) (hu : BoundaryClass k M u)
    (hv : Phi k v) (ord : u ≤ v) (nv : v ≤ 0) :
    ∃ f g : ℕ → FieldOn Ω, (∀ i, Valid k (f i)) ∧ (∀ i, Valid k (g i)) ∧
      (∀ i, f i ≤ g i) ∧ LocalL1 (dx Ω) f u ∧ LocalL1 (dx Ω) g v ∧
      MassBound (fun i => M (f i)) ∧ MassBound (fun i => M (g i)) ∧
      (∀ i, M (g i) univ = M (f i) univ) ∧
      ∀ i, ∃ K : Set Ω, IsCompact K ∧ ∀ x ∉ K, f i x = g i x := by
  obtain ⟨hu, f, hf, hl, hb⟩ := hu
  have he := fun i => total C (hf i).1 (hf i).2.1 hv nv i
  have hcollar (i : ℕ) : ∃ K : Set Ω, IsCompact K ∧ ∀ x ∉ K, f i x = (f i ⊔ shifted v i) x := by
    obtain ⟨K, hK, ho⟩ := mem_cocompact.mp (collar (hf i).2.1 nv i)
    exact ⟨K, hK, fun _ hx => (sup_eq_left.mpr (le_of_lt (ho hx))).symm⟩
  refine ⟨f, fun i => f i ⊔ shifted v i, hf, fun i => valid_max C (hf i) hv nv i,
    fun _ => le_sup_left, hl, convergence C hΩ hu hv ord (fun i => (hf i).1) hl, hb, ?_, he, hcollar⟩
  obtain ⟨d, hd, hd'⟩ := hb
  exact ⟨d, hd, fun i => (he i).trans_le (hd' i)⟩

theorem upward (C : Calculus k Ω M) (hΩ : IsOpen Ω) (hu : BoundaryClass k M u)
    (hv : Phi k v) (ord : u ≤ v) (nv : v ≤ 0) : BoundaryClass k M v := by
  obtain ⟨_, g, _, hg, _, _, hl, _, hb, _⟩ := pair C hΩ hu hv ord nv
  exact ⟨hv, g, hg, hl, hb⟩

end
end Hessian.BoundaryApprox
