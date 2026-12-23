import Hessian.RegLemma

/-! Apply the proved proportionality theorem to the real representatives
appearing in the rescaling argument. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Reg
open Conditional Rescaling
variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι

/-- The whole-space measure is fixed by its smooth approximation graph. -/
def spaceMeasure (k : ℕ) (u : FieldOn (Space ι)) : Measure (Space ι) :=
  (hessianMeasure k (u ∘ spaceChart ι)).map (spaceChart ι)

variable {A : (Space ι → ℝ) → Prop} {H : (Space ι → ℝ) → Measure (Space ι)}
    {P : (Space ι → ℝ) → Set (Space ι)}
    (E : Locality.EntireInputs volume A H P (admissible k) (spaceMeasure k))

include E in
private theorem strict_lift {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal))
    (hn : ∀ᵐ y ∂volume, f y < 0) : ∀ y, b y < 0 := by
  have hs : ∀ᵐ y ∂volume, b y < 0 := by
    filter_upwards [he,hn] with y hy hz
    exact hy.trans_lt (EReal.coe_neg'.mpr hz)
  have hle : b ≤ 0 := E.recovery hb E.zero.1 (hs.mono fun _ h => h.le)
  intro y
  refine lt_of_le_of_ne (hle y) fun hz => ?_
  obtain ⟨z,hz'⟩ := hs.exists
  exact hz'.ne (congrFun (E.strong hb hle y hz) z)

include E in
/-- The chart transports (3.3) to the original coordinates. No separate
assumption on smooth approximations or weak limits is needed here. -/
theorem rigidity (hk : 1 ≤ k) (hkn : k ≤ Fintype.card (Unit ⊕ ι)) :
    Zoom.Rigidity volume A H P := by
  intro f g hf hg _ _ nf ng hc
  obtain ⟨u,hu,eu,pu⟩ := E.lift hf
  obtain ⟨v,hv,ev,pv⟩ := E.lift hg
  let e := spaceChart ι
  let U := u ∘ e
  let V := v ∘ e
  have hU : Phi k U := hu
  have hV : Phi k V := hv
  have su : ∀ x, U x < 0 := fun x => strict_lift E hu eu nf (e x)
  have sv : ∀ x, V x < 0 := fun x => strict_lift E hv ev ng (e x)
  let w := composite U V ∘ e.symm
  have hw : w ∘ e = composite U V := by funext x; simp [w]
  have hw' : admissible k w := by
    change Phi k (w ∘ e)
    rw [hw]
    exact composite_phi hk hkn hU hV su sv
  have he : ∀ᵐ y ∂volume, w y = (mix f g y : EReal) := by
    filter_upwards [eu,ev] with y hy hz
    simp only [w,Function.comp_apply,composite,U,V,Homeomorph.apply_symm_apply,hy,hz,
      EReal.coe_ne_bot,or_self,ite_false,EReal.toReal_coe,Chain.G,mix]
  have hp : hessianMeasure k (composite U V) {x | ⊥ < U x + V x} = 0 := by
    rw [E.represent hw' he,pu,pv] at hc
    change (hessianMeasure k (w ∘ e)).map e _ = 0 at hc
    rw [hw,e.measurableEmbedding.map_apply] at hc
    refine measure_mono_null (fun x hx => ?_) hc
    exact fun h => (ne_bot_of_gt hx) (EReal.add_eq_bot_iff.mpr h)
  have iff' := paperPhi_iff (u := U) hk hkn isOpen_univ
  obtain ⟨c,hc',h⟩ := Verified.lemma_3_1 hk hkn (iff'.mpr hU)
    ((paperPhi_iff hk hkn isOpen_univ).mpr hV) su sv hp
  refine ⟨c,hc',?_⟩
  filter_upwards [eu,ev] with y hy hz
  obtain ⟨x,rfl⟩ := e.surjective y
  have ht : u (e x) = (c : EReal) * v (e x) := h x
  rw [hy,hz,← EReal.coe_mul] at ht
  exact EReal.coe_injective ht

end Hessian.Reg
