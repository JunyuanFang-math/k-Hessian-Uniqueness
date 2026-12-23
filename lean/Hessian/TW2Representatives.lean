import Hessian.TW2SectionTwo
import Hessian.TW2Patches
import Mathlib.Topology.Connected.LocallyConnected

/-! # Extended-real representatives, including the component condition on page 580 -/
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {u : Space n → EReal}

lemma kconvex_usc (hu : KConvex k Ω u) : UpperSemicontinuousOn u Ω := by
  intro x hx b hb
  obtain ⟨a,ha,hab⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  obtain ⟨c,hc,hca⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have hlt : cut c u x < a := by
    rw [← EReal.coe_lt_coe_iff, cut_eq (hu.finiteAbove x hx), max_eq_left hc.le]
    exact hca
  filter_upwards [(hu.trunc c).usc x hx a hlt,self_mem_nhdsWithin] with y hy hyΩ
  change cut c u y < a at hy
  rw [← EReal.coe_lt_coe_iff, cut_eq (hu.finiteAbove y hyΩ)] at hy
  exact ((le_max_right _ _).trans_lt hy).trans hab

def ProperOn (Ω : Domain n) (u : Space n → EReal) :=
  ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn (Ω : Set (Space n)) x, u y ≠ ⊥

lemma proper_components (hp : ProperAE volume Ω u) : ProperOn Ω u := by
  intro x hx
  by_contra! h
  have hpos : 0 < volume (connectedComponentIn (Ω : Set (Space n)) x) :=
    Measure.measure_pos_of_mem_nhds volume (connectedComponentIn_mem_nhds (Ω.isOpen.mem_nhds hx))
  have hnull : volume (connectedComponentIn (Ω : Set (Space n)) x) = 0 :=
    by
      refine measure_mono_null ?_ (ae_iff.mp hp)
      intro y hy hy'
      exact hy' (connectedComponentIn_subset _ _ hy) (h y hy)
  exact hpos.ne' hnull

theorem composition_on_components {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {v : Fin m → Space n → EReal} (hv : ∀ i, KConvex k Ω (v i))
    (hp : ∀ i, ProperAE volume Ω (v i)) (hf : ConvexOn ℝ univ f) (hm : Monotone f) :
    KConvex k Ω (compose f v) ∧ UpperSemicontinuousOn (compose f v) Ω ∧
      ProperOn Ω (compose f v) := by
  obtain ⟨ha,hb⟩ := kconvex_composition hv hp hf hm
  exact ⟨ha,kconvex_usc ha,proper_components hb⟩

/-- For proper, locally integrable input, the distribution in Lemma 2.3 is
canonical. Only the linear theorem and the spherical mean facts remain. -/
theorem mollify_potential (hk : 1 ≤ k) (L : LinearFacts n) (v : Potential Ω k)
    {V : Set (Space n)} {δ : ℝ} (hV : IsOpen V) (hm : Margin Ω V δ)
    (p : Kernel n) (D : RadialData p v.val V δ) :
    (∀ r ∈ Ioo 0 δ, ContDiffOn ℝ ∞ (moll p v.val r) V ∧
      KConvex k V (fun x => ↑(moll p v.val r x))) ∧
    ∀ x ∈ V, MonotoneOn (fun r => moll p v.val r x) (Ioo 0 δ) ∧
      Tendsto (fun r => (moll p v.val r x : EReal)) (𝓝[>] 0) (𝓝 (v.val x)) :=
  lemma2_3 hk L v.adm hV hm
    ⟨Distribution.ofFun Ω v.real volume ⊤,⟨v.proper,v.loc,rfl⟩,D⟩

end TW2
