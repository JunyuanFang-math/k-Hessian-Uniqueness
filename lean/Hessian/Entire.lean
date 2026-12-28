import Hessian.Locality
import Hessian.PoleLimit

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
open Zoom Oscillation

/-! Passing from actual admissible functions on the whole space to the
volume representatives used by the tangent construction. In particular,
the pole set is read from the upper semicontinuous representative. -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {V : Measure X} [V.IsAddHaarMeasure]

/-- Almost everywhere on all normalized dyadic balls implies almost
everywhere on the entire space. -/
theorem ae_of_balls {p : X → Prop} (h : ∀ l, ∀ᵐ x ∂balls V l, p x) : ∀ᵐ x ∂V, p x := by
  have ha : ∀ᵐ x ∂V, ∀ l : ℕ, x ∈ ball (0 : X) (2^l) → p x := by
    rw [ae_all_iff]
    intro l
    apply (ae_restrict_iff' measurableSet_ball).mp
    have hl := ae_iff.mp (h l)
    rw [balls, normalized, smul_apply, smul_eq_mul] at hl
    exact ae_iff.mpr ((mul_eq_zero.mp hl).resolve_left
      (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne))
  filter_upwards [ha] with x hx
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (dist x 0) (by norm_num : (1 : ℝ) < 2)
  exact hx l (mem_ball.mpr hl)

/-- Continuous decreasing approximation on the whole space. In the
absence of a boundary the sequences can be taken on a common domain. -/
structure GlobalApprox (B : FieldOn X → Prop) (a : ℕ → FieldOn X) (f : FieldOn X) : Prop where
  admissible : ∀ i, B (a i)
  cont : ∀ i, Continuous (a i)
  finite : ∀ i x, a i x ≠ ⊥
  mono : Antitone a
  limit : ∀ x, Tendsto (fun i => a i x) atTop (𝓝 (f x))

/-- The diagonal weighted convergence theorem [36, Theorem 2.6] is
needed only for nonnegative, locally bounded weights. -/
structure EntireBackground (B : FieldOn X → Prop) (M : FieldOn X → Measure X) : Prop where
  approx : ∀ {f}, B f → ∃ a, GlobalApprox B a f
  exp : ∀ {f}, B f → B (posExp ∘ f)
  open_eq : ∀ {f g}, B f → B g → Continuous f → Continuous g →
    ∀ U, IsOpen U → EqOn f g U → (M f).restrict U = (M g).restrict U
  tw3 : ∀ {a b : ℕ → FieldOn X} {f g}, B f → B g →
    GlobalApprox B a f → GlobalApprox B b g →
    (∀ x, 0 ≤ f x) → (∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal)) →
    LocalWeak (fun i => (M (b i)).withDensity (fun x => (a i x).toENNReal))
      ((M g).withDensity (fun x => (f x).toENNReal))

omit [V.IsAddHaarMeasure] in
/-- The strict-branch input in `EntireInputs` follows from the same
four weighted limits used in the proof on an interior patch. -/
theorem branch_entire {B : FieldOn X → Prop} {M : FieldOn X → Measure X}
    (r : Rules B M V) (bg : EntireBackground B M) {u v : FieldOn X}
    (hu : B u) (hv : B v) : BranchLocality M u v := by
  have tw {a b : ℕ → FieldOn X} {f g : FieldOn X} (hf : B f) (hg : B g)
      (ha : GlobalApprox B a f) (hb : GlobalApprox B b g) :
      LocalWeak (fun i => (M (b i)).withDensity (weight (a i))) ((M g).withDensity (weight f)) := by
    have he := bg.exp hf
    have hseq : GlobalApprox B (fun i => posExp ∘ a i) (posExp ∘ f) :=
      ⟨fun i => bg.exp (ha.admissible i), fun i => continuous_posExp.comp (ha.cont i),
     fun _ _ => EReal.coe_ennreal_ne_bot _,
       fun _ _ h x => strict_posExp.monotone (ha.mono h x),
       fun x => (continuous_posExp.tendsto _).comp (ha.limit x)⟩
    have hlim := bg.tw3 he hg hseq hb (fun x => EReal.coe_ennreal_nonneg _) (by
      intro K hK
      rcases K.eq_empty_or_nonempty with h|h
      · exact ⟨0, fun _ hx => (h ▸ hx : _ ∈ (∅ : Set X)).elim⟩
      obtain ⟨y, _, hy⟩ := ((r.upper he).upperSemicontinuousOn K).exists_isMaxOn h hK
      refine ⟨((posExp ∘ f) y).toReal, fun x hx => ?_⟩
      rw [EReal.coe_toReal (r.noTop he y) (EReal.coe_ennreal_ne_bot _)]
      exact hy hx)
    simpa only [weight, Function.comp_def, posExp, EReal.toENNReal_coe] using hlim
  obtain ⟨a, ha⟩ := bg.approx hu
  obtain ⟨b, hb⟩ := bg.approx hv
  have hw := r.max hu hv
  have hc : GlobalApprox B (fun i => a i ⊔ b i) (u ⊔ v) :=
    ⟨fun i => r.max (ha.admissible i) (hb.admissible i),
     fun i => (ha.cont i).sup (hb.cont i),
     fun i x => (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (ha.finite i x)) le_sup_left).ne',
     ha.mono.sup hb.mono,
     fun x => (ha.limit x).max (hb.limit x)⟩
  have hloc (i : ℕ) :
      (M (a i ⊔ b i)).restrict {x | b i x < a i x} =
      (M (a i)).restrict {x | b i x < a i x} :=
    bg.open_eq (hc.admissible i) (ha.admissible i) (hc.cont i) (ha.cont i) _
      (isOpen_lt (hb.cont i) (ha.cont i)) (fun _ hx => sup_eq_left.mpr (le_of_lt hx))
  let _ := r.regular hu
  let _ := r.regular hw
  have hid := transfer (r.upper hu) (r.upper hv) (r.noTop hu) (r.noTop hv)
    (fun i => (ha.cont i).measurable) (fun i => (hb.cont i).measurable)
    (tw hw hw hc hc) (tw hv hu hb ha) (tw hw hu hc ha) (tw hv hw hb hc) hloc
  intro S hS hs
  have h := congrArg (fun m : Measure X => m S) hid
  simpa only [Measure.restrict_apply hS, inter_eq_self_of_subset_left hs] using h

/-- The classical information for a single representative and the
weighted convergence used to prove strict-branch equality. The maximum principle concerns
pointwise values and the recovery law concerns volume-a.e. order. -/
structure EntireInputs (V : Measure X) (A : (X → ℝ) → Prop) (H : (X → ℝ) → Measure X)
    (P : (X → ℝ) → Set X) (B : FieldOn X → Prop) (M : FieldOn X → Measure X) : Prop where
  rules : Rules B M V
  locality : EntireBackground B M
  smul : ∀ {f}, B f → ∀ t : ℝ, 0 < t → B (fun x => (t : EReal) * f x)
  translate : ∀ {f}, A f → ∀ d : ℝ, A (fun y => f y - d)
  lift : ∀ {f}, A f → ∃ b, B b ∧ (∀ᵐ x ∂V, b x = (↑(f x) : EReal)) ∧
      P f = {x | b x = ⊥}
  represent : ∀ {a : FieldOn X} {b : X → ℝ}, B a →
      (∀ᵐ x ∂V, a x = (↑(b x) : EReal)) → H b = M a
  recovery : ∀ {u v}, B u → B v → (∀ᵐ x ∂V, u x ≤ v x) → u ≤ v
  zero : B 0 ∧ M 0 = 0
  strong : ∀ {u}, B u → u ≤ 0 → ∀ x, u x = 0 → u = 0

namespace EntireInputs

variable {A : (X → ℝ) → Prop} {H : (X → ℝ) → Measure X} {P : (X → ℝ) → Set X}
    {B : FieldOn X → Prop} {M : FieldOn X → Measure X} (E : EntireInputs V A H P B M)
    {f g : X → ℝ} {u v : FieldOn X}

include E in
theorem strict (hf : A f) (hne : H f ≠ 0) (hn : ∀ l, ∀ᵐ x ∂balls V l, f x ≤ 0) :
    ∀ᵐ x ∂V, f x < 0 := by
  obtain ⟨b, hb, he, _⟩ := E.lift hf
  have hle : b ≤ 0 := by
    apply E.recovery hb E.zero.1
    filter_upwards [he, ae_of_balls hn] with x hx h
    rw [hx]
    exact EReal.coe_nonpos.mpr h
  have hlt (x : X) : b x < 0 := by
    apply lt_of_le_of_ne (hle x)
    intro hx
    exact hne ((E.represent hb he).trans ((congrArg M (E.strong hb hle x hx)).trans E.zero.2))
  filter_upwards [he] with x hx
  apply EReal.coe_lt_coe_iff.mp
  rw [EReal.coe_zero, ← hx]
  exact hlt x

include E in
theorem toEntire {k : ℕ} : Zoom.Entire V k A H P := by
  refine ⟨E.translate, ?_, ?_, E.strict⟩
  · intro f hf
    obtain ⟨b, hb, _, he⟩ := E.lift hf
    rw [he]
    exact measurableSet_eq_fun (E.rules.upper hb).measurable measurable_const
  · intro f g hf hg
    obtain ⟨u, hu, hw, hp⟩ := E.lift hf
    obtain ⟨v, hv, hz, hq⟩ := E.lift hg
    rw [hp, hq]
    exact off_poles_real E.rules (branch_entire E.rules E.locality) E.smul E.represent hu hv hw hz

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [V.IsAddHaarMeasure] in
include E in
/-- Proportionality includes the poles after recovering both
inequalities between the actual admissible representatives. -/
theorem pointwise (hu : B u) (hv : B v)
    (hw : ∀ᵐ x ∂V, u x = (↑(f x) : EReal)) (hz : ∀ᵐ x ∂V, v x = (↑(g x) : EReal))
    (hprop : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂V, f x = c * g x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c : EReal) * v x := by
  obtain ⟨c, hc, he⟩ := hprop
  have hm := E.smul hv c hc
  have hae : ∀ᵐ x ∂V, u x = (c : EReal) * v x := by
    filter_upwards [hw, hz, he] with x hw' hz' he'
    rw [hw', hz', he', EReal.coe_mul]
  have h₁ := E.recovery hu hm (hae.mono fun _ h => h.le)
  have h₂ := E.recovery hm hu (hae.mono fun _ h => h.ge)
  exact ⟨c, hc, fun x => le_antisymm (h₁ x) (h₂ x)⟩

end EntireInputs
end Hessian.Locality
