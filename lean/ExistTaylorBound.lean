import ExistTaylorDef

/-! Semiconcavity gives an upper bound for the entire Hessian measure.
For sufficiently large a, the difference a|x|²-u is convex and hence
admissible. Superadditivity gives the desired domination directly. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.Taylor
open TW2Bridge
variable {n k : ℕ} {D : Set (Point n)}

theorem coord_norm (z : TW2.Space n) : ‖coord n z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le z i

theorem norm_sq (z : TW2.Space n) : Quadratic.normSq (coord n z) = ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Quadratic.normSq,sq]
  rfl

/-- The midpoint inequality cancels the linear term in a quadratic test. -/
theorem midpoint_phi (ho : IsOpen D) (g : Point n → ℝ) (hg : Continuous g)
    (h : ∀ x z, 2 * g x ≤ g (x + z) + g (x - z)) :
    Phi k (liftField (fun x : D => g x.val)) := by
  refine ⟨(continuous_coe_real_ereal.comp (hg.comp continuous_subtype_val)).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,?_,?_⟩
  · rintro _ _ ⟨x,hx⟩
    exact ⟨x,hx,EReal.coe_ne_bot _⟩
  rintro x c p A hs ⟨hc,ht⟩
  have he : g x.val = c := EReal.coe_eq_coe_iff.mp hc
  have hq : ∀ᶠ y in 𝓝 x.val, g y ≤ c + (∑ i, p i * (y i - x.val i)) +
      (∑ i, ∑ j, A i j * (y i - x.val i) * (y j - x.val j)) / 2 := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x,eventually_map]
    exact ht.mono fun _ hy => EReal.coe_le_coe_iff.mp hy
  have hn : Tendsto (fun y : Point n => x.val - (y - x.val)) (𝓝 x.val) (𝓝 x.val) := by
    have ht' : Continuous (fun y : Point n => x.val - (y - x.val)) := by fun_prop
    have h' := ht'.tendsto x.val
    rw [sub_self,sub_zero] at h'
    exact h'
  apply (Locality.zero_admissible (k := k) ho).test x 0 0 A hs
  refine ⟨EReal.coe_zero.symm,?_⟩
  have hpair : ∀ᶠ y in 𝓝 x.val,
      0 ≤ (∑ i, ∑ j, A i j * (y i - x.val i) * (y j - x.val j)) / 2 := by
    filter_upwards [hq,hn.eventually hq] with y hy hy'
    have ha := h x.val (y - x.val)
    rw [he,add_sub_cancel] at ha
    simp only [Pi.sub_apply,sub_sub_cancel_left,mul_neg,neg_mul,neg_neg,
      Finset.sum_neg_distrib] at hy'
    linarith
  filter_upwards [continuous_subtype_val.continuousAt.eventually hpair] with y hy
  simpa using EReal.coe_nonneg.mpr hy

theorem opposite (x z : Point n) :
    Quadratic.normSq (x + z) + Quadratic.normSq (x - z) =
      2 * Quadratic.normSq x + 2 * Quadratic.normSq z := by
  unfold Quadratic.normSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring

theorem absolute (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D) {u : Point n → ℝ}
    (hu : Continuous u) (ha : Phi k (liftField (fun x : D => u x.val))) {C : ℝ}
    (hsemi : ∀ x h, u (x+h) + u (x-h) - 2*u x ≤ C*‖h‖^2) :
    hessianMeasure k (liftField (fun x : D => u x.val)) ≪ dx D := by
  let a := |C|
  have hpos : 0 ≤ a := abs_nonneg _
  let q := Quadratic.q (n := n) a 0
  have hq (x z : Point n) : 2 * (q x - u x) ≤ (q (x+z) - u (x+z)) + (q (x-z) - u (x-z)) := by
    have hz : ‖z‖^2 ≤ Quadratic.normSq z := by
      obtain ⟨v,rfl⟩ := (coord n).surjective z
      rw [norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (coord_norm _) _
    have hb := (hsemi x z).trans (mul_le_mul
      (show C ≤ 2*a from by unfold a; linarith [le_abs_self C,abs_nonneg C])
      hz (sq_nonneg _) (by positivity))
    simp only [q,Quadratic.q,add_zero]
    linarith [congrArg (fun t => a*t) (opposite x z)]
  have hp := midpoint_phi (k := k) ho (q-u) ((Quadratic.smooth _ _).continuous.sub hu) hq
  have h := (addition hk hkn ho ha hp).2
  have he : liftField (fun x : D => u x.val) + liftField (fun x : D => (q-u) x.val) =
      liftField (fun x : D => q x.val) := by
    funext x
    simp only [liftField,Pi.add_apply,Pi.sub_apply,← EReal.coe_add,add_sub_cancel]
  rw [he,Quadratic.measure_eq ho (hessian_graph hk hkn ho) hpos 0] at h
  intro E hE
  have hl := Measure.le_iff'.mp h E
  rw [add_apply,smul_apply,hE,smul_zero] at hl
  exact nonpos_iff_eq_zero.mp ((le_add_right le_rfl).trans hl)

end Hessian.Verified.Taylor
