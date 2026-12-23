import Hessian.TW2Composition
import Hessian.TW2Mollification
import Hessian.TW2Differentiation
import Hessian.TW2SmoothDual

/-! # Assembling the Section 2 arguments and recording their precise inputs -/
noncomputable section
open Filter Set MeasureTheory Topology Metric
open scoped ContDiff Distributions
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {V : Set (Space n)} {δ : ℝ}
  {p : Kernel n} {u : Space n → EReal}

/-- Classical constant-coefficient linear result on open sets. -/
def LinearFacts (n : ℕ) := ∀ W : Domain n, LinearRepresentation W

/-- Analytic inputs for one function. The differentiation proof tests the distribution on
the reflected translated kernel. -/
structure MollData (Ω : Domain n) (V : Set (Space n)) (δ : ℝ)
    (p : Kernel n) (u : Space n → EReal) where
  T : 𝓓'(Ω, ℝ)
  rep : Represents T u
  radial : RadialData p u V δ

theorem lemma2_3 (hk : 1 ≤ k) (L : LinearFacts n) (hu : KConvex k Ω u)
    (hV : IsOpen V) (hm : Margin Ω V δ) (D : MollData Ω V δ p u) :
    (∀ r ∈ Ioo 0 δ, ContDiffOn ℝ ∞ (moll p u r) V ∧
      KConvex k V (fun x => ↑(moll p u r x))) ∧
    ∀ x ∈ V, MonotoneOn (fun r => moll p u r x) (Ioo 0 δ) ∧
      Tendsto (fun r => (moll p u r x : EReal)) (𝓝[>] 0) (𝓝 (u x)) := by
  refine ⟨fun r hr => ?_, fun x hx => ⟨D.radial.mono hx, D.radial.limit hm hu hx⟩⟩
  have hs := moll_smooth p hm D.rep.2.1 hr
  refine ⟨hs, smooth_dual hk (L ⟨V,hV⟩) (hs.of_le (by simp)) ?_⟩
  intro x hx A ha
  obtain ⟨φ, he, hh⟩ := differentiate_kernel p hm D.rep hr hx
  rw [hh]
  apply (distribution_criterion hk (L Ω) D.T).mp ⟨u,D.rep,hu⟩ A ha φ
  intro y
  rw [he]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.1.le _)) (p.nonneg _)

/-- Data is only required on finite truncations, even on components where
the original function is identically minus infinity. -/
def TruncatedData (Ω : Domain n) (V : Set (Space n)) (δ : ℝ)
    (p : Kernel n) (u : Space n → EReal) :=
  ∀ a : ℝ, MollData Ω V δ p (fun x => ↑(cut a u x))

/-- Bounded truncations on compact subsets are locally integrable even for
an improper potential. -/
lemma cut_locally_integrable (hu : KConvex k Ω u) (a : ℝ) :
    LocallyIntegrableOn (cut a u) Ω volume := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hs hK
  have h := (hu.trunc a).usc.mono hs
  obtain ⟨B,hB⟩ := h.bddAbove_of_isCompact hK
  have hmeas : AEMeasurable (cut a u) (volume.restrict K) :=
    aemeasurable_restrict_of_measurable_subtype hK.measurableSet
      ((upperSemicontinuousOn_iff_restrict.mpr h).measurable)
  have hi : IntegrableOn (fun _ => |a|+|B|) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  refine hi.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hlo : a ≤ cut a u x := by
    rw [← EReal.coe_le_coe_iff, cut_eq (hu.finiteAbove x (hs hx))]
    exact le_max_left _ _
  have hup : cut a u x ≤ B := hB ⟨x,hx,rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [abs_nonneg B,abs_nonneg a,neg_le_abs a,le_abs_self B]

/-- Only the radial disintegration and the spherical mean properties must be
supplied for the truncations. -/
def RadialInput (V : Set (Space n)) (δ : ℝ) (p : Kernel n) (u : Space n → EReal) :=
  ∀ a : ℝ, Nonempty (RadialData p (fun x => ↑(cut a u x)) V δ)

def truncationData (hu : KConvex k Ω u) (h : RadialInput V δ p u) :
    TruncatedData Ω V δ p u := fun a =>
  { T := Distribution.ofFun Ω (cut a u) volume ⊤
    rep := ⟨Eventually.of_forall fun _ _ => EReal.coe_ne_bot _,
      by simpa only [EReal.toReal_coe] using cut_locally_integrable hu a, rfl⟩
    radial := (h a).some }

def kernelRegularizer (hk : 1 ≤ k) (L : LinearFacts n) (hu : KConvex k Ω u)
    (hV : IsOpen V) (hm : Margin Ω V δ) (D : TruncatedData Ω V δ p u) :
    Regularizer (Tests n k) V u where
  δ := δ
  pos := hm.1
  R a := moll p (fun x => ↑(cut a u x))
  smooth a r hr := moll_smooth p hm (D a).rep.2.1 hr
  valid a r hr := ((lemma2_3 hk L (hu.trunc a).lift hV hm (D a)).1 r hr).2
  order x hx a b r s hr hs hab hrs := by
    apply le_trans _ ((D b).radial.mono hx hr hs hrs)
    apply moll_order p hm hx hr (D a).rep.2.1 (D b).rep.2.1
    intro y hy
    simp only [EReal.toReal_coe]
    exact cut_mono (hu.finiteAbove y hy) hab le_rfl
  limit x hx a := EReal.tendsto_coe.mp ((D a).radial.limit hm (hu.trunc a).lift hx)

theorem lemma2_4_kernel (hk : 1 ≤ k) (L : LinearFacts n)
    (D : KConvex k Ω u → ∀ V, Interior V Ω → ∀ δ, Margin Ω V δ →
      RadialInput V δ p u) :
    KConvex k Ω u ↔ ∀ V, Interior V Ω → Approx (Tests n k) V u := by
  apply lemma2_4 Ω.isOpen
  intro hu V hV
  obtain ⟨δ,hδ,hsub⟩ := hV.compact.exists_cthickening_subset_open Ω.isOpen hV.inside
  have hm : Margin Ω V δ :=
    ⟨hδ, fun _ hx => (closedBall_subset_cthickening (subset_closure hx) δ).trans hsub⟩
  exact ⟨kernelRegularizer hk L hu hV.isOpen hm (truncationData hu (D hu V hV δ hm))⟩

theorem kconvex_composition {m : ℕ} {f : (Fin m → ℝ) → ℝ} {v : Fin m → Space n → EReal}
    (hv : ∀ i, KConvex k Ω (v i)) (hp : ∀ i, ProperAE volume Ω (v i))
    (hf : ConvexOn ℝ univ f) (hm : Monotone f) :
    KConvex k Ω (compose f v) ∧ ProperAE volume Ω (compose f v) :=
  lemma2_5_proper hv hp hf hm

end TW2
