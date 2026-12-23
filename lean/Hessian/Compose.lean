import Hessian.ClassicalBounds
import Hessian.Mix
import Hessian.Locality

/-! The auxiliary combination on an open domain. Smoothness is needed
only eventually on each compact subset. Convergence refers to volume
and the admissible representative is supplied by local L¹ closure. -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hessian.Compose
noncomputable section
variable {n k : ℕ} {D : Set (Point n)} {M : FieldOn D → Measure D}
variable {u v : FieldOn D}

/-- Interior regularizations with measurable negative extensions.
Outside the interior sets the extensions need not be admissible. -/
structure Regularizes (k : ℕ) (u : FieldOn D) (f : ℕ → Point n → ℝ) : Prop where
  neg : ∀ m (x : D), f m x.val < 0
  meas : ∀ m, Measurable (fun x : D => f m x.val)
  conv : LocalL1 (dx D) (fun m x => ↑(f m x.val)) u
  smooth : ∀ K : Set D, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K,
    ContDiffAt ℝ 2 (f m) x.val ∧ Chain.Admissible k (hessian (f m) x.val)

/-- Classical graph, interior approximation, and closure under local
L¹ convergence. None of these inputs concerns the combination G. -/
structure Background (k : ℕ) (D : Set (Point n)) (M : FieldOn D → Measure D) : Prop where
  graph : ∀ {a}, Phi k a → HasHessian k a (M a)
  regularize : ∀ {a : FieldOn D}, Phi k a → (∀ x, a x < 0) → ∃ f, Regularizes k a f
  closed : ∀ (q : D → ℝ) (f : ℕ → Point n → ℝ),
    (∀ K : Set D, IsCompact K → IntegrableOn q K (dx D)) →
    Approximates k (liftField q) f → ∃ w : FieldOn D, Phi k w ∧ w =ᵐ[dx D] liftField q

theorem smooth_mix (hp : Chain.MixedPositivity n k)
    {f g : Point n → ℝ} {x : Point n} (h1 : ContDiffAt ℝ 2 f x)
    (h2 : ContDiffAt ℝ 2 g x) (a : Chain.Admissible k (hessian f x))
    (b : Chain.Admissible k (hessian g x)) (hf : f x < 0) (hg : g x < 0) :
    ContDiffAt ℝ 2 (Rescaling.mix f g) x ∧ closedCone k (hessian (Rescaling.mix f g) x) := by
  have hz := add_neg hf hg
  refine ⟨(h1.add h2).add ((h1.mul h2).div (h1.add h2) hz.ne), ?_⟩
  change closedCone k (hessian (fun y => Chain.G (f y) (g y)) x)
  rw [Chain.hessian_G h1 h2 hz]
  obtain ⟨_, _, ha, _, hb, _⟩ := Chain.weights _ _ hf hg
  exact (((a.smul (zero_le_one.trans ha)).add (b.smul (zero_le_one.trans hb)) hp).add
    ((Chain.rank_admissible k _).smul (by positivity)) hp).2

/-- The Lipschitz estimate on the closed negative quadrant gives convergence
on every compact set, including those meeting the pole set. -/
theorem approx_mix (hp : Chain.MixedPositivity n k) (hu : Phi k u)
    (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0)
    {f g : ℕ → Point n → ℝ} (hf : Regularizes k u f) (hg : Regularizes k v g) :
    Approximates k
      (liftField (Rescaling.mix (fun x => (u x).toReal) (fun x => (v x).toReal)))
      (fun m => Rescaling.mix (f m) (g m)) := by
  constructor
  · intro K hK
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2)
      ((hf.conv K hK).add (hg.conv K hK)) (Or.inr ENNReal.ofReal_ne_top)
    simp only [EReal.toReal_coe, add_zero, mul_zero] at ht
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).squeeze ht (fun _ => zero_le) ?_
    intro m
    have hmeas : Measurable (fun x : D => ENNReal.ofReal |f m x.val - (u x).toReal|) :=
      (continuous_abs.measurable.comp ((hf.meas m).sub hu.upper.measurable.ereal_toReal)).ennreal_ofReal
    simp only [liftField, EReal.toReal_coe]
    rw [← lintegral_add_left hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Rescaling.mix_lip (hf.neg m x).le (hg.neg m x).le
      (EReal.toReal_nonpos (su x).le) (EReal.toReal_nonpos (sv x).le))
  · intro K hK
    filter_upwards [hf.smooth K hK, hg.smooth K hK] with m hm hn
    intro x hx
    exact smooth_mix hp (hm x hx).1 (hn x hx).1 (hm x hx).2 (hn x hx).2
      (hf.neg m x) (hg.neg m x)

/-- Admissible representative of the auxiliary function and its Hessian
measure on D. The equality is with respect to volume. -/
theorem exists_graph (h : Background k D M) (hp : Chain.MixedPositivity n k)
    (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) :
    ∃ w : FieldOn D, HasHessian k w (M w) ∧ ∀ᵐ x ∂dx D,
      w x = (↑(Rescaling.mix (fun y => (u y).toReal) (fun y => (v y).toReal) x) : EReal) := by
  obtain ⟨f, hf⟩ := h.regularize hu su
  obtain ⟨g, hg⟩ := h.regularize hv sv
  have hi : ∀ K : Set D, IsCompact K → IntegrableOn
      (Rescaling.mix (fun x => (u x).toReal) (fun x => (v x).toReal)) K (dx D) :=
    fun K hK => Rescaling.mix_integrable ((h.graph hu).integrable K hK)
      ((h.graph hv).integrable K hK)
      (Eventually.of_forall fun x => EReal.toReal_nonpos (su x).le)
      (Eventually.of_forall fun x => EReal.toReal_nonpos (sv x).le)
  obtain ⟨w, hw, heq⟩ := h.closed _ _ hi (approx_mix hp hu su sv hf hg)
  exact ⟨w, h.graph hw, heq⟩

end
end Hessian.Compose
