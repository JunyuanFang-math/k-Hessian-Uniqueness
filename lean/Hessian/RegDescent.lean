import Hessian.RegEntire
import Hessian.RegOne
import Hessian.RegWeak
import Hessian.RegMix

/-! Lemma 3.1 for 1 ≤ k ≤ n/2. Use the Hessian graph of the one composite
G(U,V), so a measure law for arbitrary real-valued limits is unnecessary. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Hessian.Reg
open ClassicalBounds Conditional
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

private theorem pair_limit (hk : 1 ≤ k) (hn : 2*k ≤ N) (P : Pair ι k)
    (hu : Measurable P.U) (hv : Measurable P.V)
    {w : FieldOn D} {μ : Measure D} (hg : HasHessian k w μ)
    (he : ∀ᵐ x ∂dx D, w x = (W P.U P.V (spaceChart ι x) : EReal))
    (hp : ∀ᵐ y ∂μ.map (spaceChart ι), Tendsto (fun m => P.z m y) atTop atBot) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, P.U x = c * P.V x := by
  have h := estimates hk hn
  have hw : Measurable (W P.U P.V) := (hu.add hv).add ((hu.mul hv).div (hu.add hv))
  obtain ⟨_,hl⟩ := local_limit (fun i => (P.gw h i).1.continuous) hw
    (b := fun x => 2 * |(P.U + P.V) x|)
    (fun R hr => (P.localInt R hr).abs.const_mul 2) P.w_envelope P.w_lim
  obtain ⟨ν,hν,hF,hlim⟩ := smooth_upper hg (P.gw h) he hl
  let _ := hg.radon.1
  let _ : IsFiniteMeasureOnCompacts (μ.map (spaceChart ι)) := by
    refine ⟨fun K hK => ?_⟩
    rw [(spaceChart ι).measurableEmbedding.map_apply]
    exact ((spaceChart ι).isCompact_preimage.mpr hK).measure_lt_top
  have hupper (K : Set Y) (hK : IsCompact K) (ε : ℝ)
      (hε : (μ.map (spaceChart ι)).real K < ε) :
      ∀ᶠ m in atTop, (ν m).real K < ε := by
    have hlt : μ.map (spaceChart ι) K < ENNReal.ofReal ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt hK.measure_lt_top.ne).mpr hε
    filter_upwards [((limsup_le_iff).mp (hlim K hK)) _ hlt] with m hm
    exact ENNReal.toReal_lt_of_lt_ofReal hm
  by_cases h1 : k = 1
  · subst k
    exact P.proportional_one h hu hv hupper hp hF
  have hk' : 2 ≤ k := by omega
  refine (P.T h).proportional hk' hn (fun i hi => P.bounds h hn hi
      (Newton.provedLaws h.dimension (by omega) (by omega)))
    (μ := μ.map (spaceChart ι)) (ν := ν) (u := P.u) (v := P.v) hu hv
    (fun m => ⟨(P.hu m).1.of_le (by norm_num), (P.hv m).1.of_le (by norm_num)⟩)
    (fun m x => ⟨(P.hu m).2.1 x, (P.hv m).2.1 x⟩) rfl P.lim hupper hp ?_ (fun m => rfl)
  intro m K hK
  rw [hF m K hK]
  simpa only [Nat.sub_add_cancel hk] using P.energy_dom h (k-1) (by omega) m hK

/-- Recover limits at every pole separately from convergence for volume. -/
private theorem one_field (hk : 1 ≤ k) (hkn : k ≤ N)
    {u : FieldOn D} (hu : Phi k u) (su : ∀ x, u x < 0) :
    ∃ (f : Y → ℝ) (a : ℕ → Y → ℝ), Measurable f ∧ LocallyIntegrable f volume ∧
      (∀ᵐ x ∂dx D, u x = (f (spaceChart ι x) : EReal)) ∧
      (∀ m, good k (a m)) ∧ Antitone a ∧
      (∀ᵐ y ∂volume, f y < 0 ∧ Tendsto (fun m => a m y) atTop (𝓝 (f y))) ∧
      ∀ x, u x = ⊥ → Tendsto (fun m => a m (spaceChart ι x)) atTop atBot := by
  let e := spaceChart ι
  let b := u ∘ e.symm
  let f := fun y => (b y).toReal
  have hb : admissible k b := by
    have hid : b ∘ e = u := by funext x; simp [b]
    change Phi k (b ∘ e)
    rw [hid]
    exact hu
  have hrep : ∀ᵐ x ∂dx D, u x = (f (e x) : EReal) := by
    filter_upwards [(Approx.local_integrability hk isOpen_univ hu).1] with x hx
    simp only [f, b, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (EReal.coe_toReal (hu.noTop x) hx).symm
  have he : ∀ᵐ y ∂volume, b y = (f y : EReal) := by
    rw [← (space_volume ι).map_eq, (spaceChart ι).measurableEmbedding.ae_map_iff]
    filter_upwards [hrep] with x hx
    change u (e.symm (e x)) = _
    rw [e.symm_apply_apply]
    exact hx
  have hn : ∀ᵐ y ∂volume, f y < 0 := by
    filter_upwards [he] with y hy
    exact EReal.coe_lt_coe_iff.mp (by rw [← hy,EReal.coe_zero]; exact su _)
  obtain ⟨hi,a,ha,hanti,hl⟩ := smooth_ae hk hkn hb he hn
  have hbu : UpperSemicontinuous b := hu.upper.comp e.symm.continuous
  refine ⟨f,a,hbu.measurable.ereal_toReal,hi,hrep,ha,hanti,hn.and hl,?_⟩
  intro x hx
  have hbx : b (e x) = ⊥ := by simp [b,hx]
  exact at_pole hk ha hanti hi hl hbu he hbx

/-- The two sequences are chosen independently. Their sum tends to −∞
on the union of the two pole sets, as required in (3.3). -/
theorem on_space (hk : 1 ≤ k) (hn : 2*k ≤ N) {u v : FieldOn D}
    (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0)
    {μ : Measure D} (hg : HasHessian k (composite u v) μ)
    (hc : μ {x | ⊥ < u x + v x} = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, u x = (c : EReal) * v x := by
  have hkn : k ≤ N := by omega
  obtain ⟨f,a,mf,if',ef,ha,aa,fa,pa⟩ := one_field (ι := ι) hk hkn hu su
  obtain ⟨g,b,mg,ig',eg,hb,ab,gb,pb⟩ := one_field (ι := ι) hk hkn hv sv
  let P : Pair ι k := {
    u := a, v := b, U := f, V := g, hu := ha, hv := hb
    anti := fun _ _ h y => add_le_add (aa h y) (ab h y)
    lim := by
      filter_upwards [fa,gb] with y hy hz
      exact ⟨hy.1,hz.1,hy.2,hz.2⟩
    localInt := fun R _ => (if'.add ig').integrableOn_isCompact (isCompact_closedBall 0 R) }
  have he : ∀ᵐ x ∂dx D, composite u v x = (W f g (spaceChart ι x) : EReal) := by
    filter_upwards [ef,eg] with x hx hy
    simp only [composite, hx, hy, EReal.coe_ne_bot, or_self, ite_false, EReal.toReal_coe, W]
  have hcharge : ∀ᵐ x ∂μ, u x = ⊥ ∨ v x = ⊥ := by
    apply ae_iff.mpr
    refine measure_mono_null (fun x hx => ?_) hc
    exact bot_lt_iff_ne_bot.mpr fun h => hx (EReal.add_eq_bot_iff.mp h)
  have hp : ∀ᵐ y ∂μ.map (spaceChart ι), Tendsto (fun m => P.z m y) atTop atBot := by
    rw [(spaceChart ι).measurableEmbedding.ae_map_iff]
    filter_upwards [hcharge] with x hx
    change Tendsto (fun m => a m (spaceChart ι x) + b m (spaceChart ι x)) atTop atBot
    rcases hx with hx|hx
    · exact tendsto_atBot_mono (fun m => add_le_of_nonpos_right ((hb m).2.1 _).le) (pa x hx)
    · exact tendsto_atBot_mono (fun m => add_le_of_nonpos_left ((ha m).2.1 _).le) (pb x hx)
  obtain ⟨c,hc',h⟩ := pair_limit hk hn P mf mg hg he hp
  have hm := hv.positive_multiple hc'
  have heq : ∀ᵐ x ∂dx D, u x = (c : EReal) * v x := by
    filter_upwards [ef,eg,(space_volume ι).quasiMeasurePreserving.ae h] with x hx hy he'
    change f (spaceChart ι x) = c * g (spaceChart ι x) at he'
    rw [hx,hy,he',EReal.coe_mul]
  have h₁ := Approx.representatives hk isOpen_univ hu hm (heq.mono fun _ h => h.le)
  have h₂ := Approx.representatives hk isOpen_univ hm hu (heq.mono fun _ h => h.ge)
  exact ⟨c,hc',fun x => le_antisymm (h₁ x) (h₂ x)⟩

end Hessian.Reg
