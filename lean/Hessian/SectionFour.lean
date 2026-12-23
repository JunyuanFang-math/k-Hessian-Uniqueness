import Hessian.WindowTheory
import Hessian.WindowChart
import Hessian.GoodDensity
import Hessian.EstLocal

/-! The rescaling and local-to-global arguments of Section 4 with the
actual Hessian graph. The Liouville argument uses the projected comparison on balls. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian
open Conditional Reg Zoom Hessian.Oscillation Tangent
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

namespace Domain

def concrete (hk : 2 ≤ k) (hn : 2*k ≤ N) : Inputs ι k where
  A := realAdmissible k
  P := realPoles k
  H := realMeasure k
  G := onBall k
  limit := zoom_theory (by omega) hn
  liouville := Perron.direct_on_unit hk (by omega)
  entire := Reg.entire (by omega) (by omega)

def canonical_chart (hk : 2 ≤ k) (hn : 2*k ≤ N)
    {Ω : Set (Point N)} (ho : IsOpen Ω) : Chart (concrete (ι := ι) hk hn) Ω where
  dim := rfl
  e := fun x => plane ι x.val
  embedding := window_embedding ho
  vol := window_volume ho
  global := by
    intro u τ hg R hR f he y r hr hs
    exact window_chart (ι := ι) (by omega) ho hg hR he hr hs
  localGraph := by
    intro Q u τ hg R hR f he y r hr hs
    exact window_chart (ι := ι) (by omega) (Restriction.isOpen ho Q) hg hR he hr hs

theorem canonical {n : ℕ} {Ω : Set (Point n)} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hd : N = n) (ho : IsOpen Ω) :
    ∃ I : Inputs ι k, Nonempty (Chart I Ω) := by
  subst n
  exact ⟨_,⟨canonical_chart (ι := ι) hk hn ho⟩⟩

end Domain
namespace Verified
variable {x : Space ι} {r : ℝ} {u v : Space ι → ℝ} {τ σ ν : Measure (Space ι)}

/-- Lemma 4.1 for real representatives on a ball at a pole of u.
The profile records the decreasing radii, centering, both local L¹ limits
and the growth bound for all real R ≥ 1. -/
theorem lemma_4_1 (hk : 2 ≤ k) (hn : 2*k ≤ N)
    (hr : 0 < r) (gu : onBall (ι := ι) k x r u τ) (gv : onBall (ι := ι) k x r v σ)
    (hu : Measurable u) (hv : Measurable v) (iu : LocallyIntegrable u volume)
    (iv : LocallyIntegrable v volume) (nu : ∀ y, u y ≤ 0) (nv : ∀ y, v y ≤ 0)
    {z : Y → EReal} (hz : UpperSemicontinuousAt z x) (hp : z x = ⊥)
    (he : ∀ᵐ y ∂volume.restrict (ball x r), (u y : EReal) = z y) :
    ∃ W : Zoom.Profile (volume : Measure Y) x u v, realAdmissible k W.f ∧ realAdmissible k W.g ∧
      (∫ y, W.f y ∂balls (volume : Measure Y) 0) = 0 ∧ (∫ y, W.g y ∂balls (volume : Measure Y) 0) = 0 ∧
      (∫ y, |W.f y| ∂balls (volume : Measure Y) 0) + (∫ y, |W.g y| ∂balls (volume : Measure Y) 0) = 1 := by
  have T := zoom_theory (by omega : 1 ≤ k) hn
  have hi : IntegrableOn u (ball x r) volume :=
    (iu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨W⟩ := extract T hr gu gv hu hv iu iv nu nv (pole_means volume x hr hi hz hp he)
  let _ : ∀ l, IsFiniteMeasure (balls (volume : Measure Y) l) :=
    fun l => by let _ := prob (volume : Measure Y) l; infer_instance
  exact ⟨W,(T.weak (change_expands T hr gu W.hs W.ht W.small W.m) W.left).1,
    (T.weak (change_expands T hr gv W.hs W.ht W.small W.n) W.right).1,
    tendsto_nhds_unique (W.left.integrals 0) (by simp [W.mf]),
    tendsto_nhds_unique (W.right.integrals 0) (by simp [W.mg]),
    tendsto_nhds_unique ((W.left.abs.integrals 0).add (W.right.abs.integrals 0))
      (by simp [W.unit])⟩

/-- The convergence, pair identities and universal transfer in Lemma 4.2
do not require any smooth Dirichlet theorem or gradient estimate. Only
the nonvanishing conclusion in the next theorem uses Lemma 4.3. -/
theorem lemma_4_3_limits (hk : 2 ≤ k) (hn : 2*k ≤ N)
    [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    (W : Zoom.Profile (volume : Measure Y) x u v) (hr : 0 < r)
    (gu : onBall (ι := ι) k x r u τ) (gv : onBall (ι := ι) k x r v σ)
    (hτ : Good τ ν x) (hσ : Good σ ν x) (hle : ν ≤ τ) :
    ∃ β : Measure Y, IsLocallyFiniteMeasure β ∧
      Vague (fun j => rescale x (W.s j) (W.c k j) ν) β ∧
      realMeasure k W.f = ENNReal.ofReal (density τ ν x) • β ∧
      realMeasure k W.g = ENNReal.ofReal (density σ ν x) • β ∧
      ∀ ζ : Measure Y, IsLocallyFiniteMeasure ζ → Good ζ ν x →
        Vague (fun j => rescale x (W.s j) (W.c k j) ζ) (ENNReal.ofReal (density ζ ν x) • β) := by
  have T := zoom_theory (by omega : 1 ≤ k) hn
  obtain ⟨_,hf,hμ⟩ := T.weak (change_expands T hr gu W.hs W.ht W.small W.m) W.left
  obtain ⟨_,hg,hζ⟩ := T.weak (change_expands T hr gv W.hs W.ht W.small W.n) W.right
  have ha := one_pos.trans_le (hτ.one_le hle)
  let β := ENNReal.ofReal (density τ ν x)⁻¹ • realMeasure k W.f
  have hν : Vague (fun j => rescale x (W.s j) (W.c k j) ν) β :=
    hτ.of_dominating W.hs W.small (W.cp k) hle ha hμ
  let : IsFiniteMeasureOnCompacts β := scaled_finite (realMeasure k W.f) _
  let : IsFiniteMeasureOnCompacts (ENNReal.ofReal (density σ ν x) • β) := scaled_finite β _
  have hp : realMeasure k W.f = ENNReal.ofReal (density τ ν x) • β := by
    dsimp [β]
    rw [smul_smul, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_smul]
  have hq := hζ.unique (hσ.transfer W.hs W.small (W.cp k) hν)
  exact ⟨β, inferInstance,
    hν, hp, hq, fun _ _ h => h.transfer W.hs W.small (W.cp k) hν⟩

/-- Lemma 4.2. Differentiation and domination already imply a ≥ 1.
Convergence of the first Hessian measure determines the tangent measure,
so all additional tests use exactly the sequence from Lemma 4.1. -/
theorem lemma_4_3 (hk : 2 ≤ k) (hn : 2*k ≤ N)
    [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure σ]
    (W : Zoom.Profile (volume : Measure Y) x u v) (hr : 0 < r)
    (gu : onBall (ι := ι) k x r u τ) (gv : onBall (ι := ι) k x r v σ)
    (hτ : Good τ ν x) (hσ : Good σ ν x) (hle : ν ≤ τ) :
    ∃ β : Measure Y, IsLocallyFiniteMeasure β ∧ β ≠ 0 ∧
      Vague (fun j => rescale x (W.s j) (W.c k j) ν) β ∧
      realMeasure k W.f = ENNReal.ofReal (density τ ν x) • β ∧
      realMeasure k W.g = ENNReal.ofReal (density σ ν x) • β ∧
      ∀ ζ : Measure Y, IsLocallyFiniteMeasure ζ → Good ζ ν x →
        Vague (fun j => rescale x (W.s j) (W.c k j) ζ) (ENNReal.ofReal (density ζ ν x) • β) := by
  have T := zoom_theory (by omega : 1 ≤ k) hn
  have L := Perron.direct_on_unit hk (by omega : k ≤ N)
  obtain ⟨_,_,β,hfin,hne,hl,hf,hg⟩ := W.tangent T L hr gu gv hτ hσ hle (hτ.one_le hle)
  let _ := hfin
  refine ⟨β,hfin,hne,hl,hf,hg,?_⟩
  intro ζ hζ hd
  exact hd.transfer W.hs W.small (W.cp k) hl

section
variable {n : ℕ} {Ω : Set (Point n)} {a b : FieldOn Ω} {μ : Measure Ω}
    (hk : 2 ≤ k) (hn : 2*k ≤ n) (ho : IsOpen Ω)
    (ha : Phi k a) (hb : Phi k b) (h₁ : μ ≤ hessianMeasure k a) (h₂ : μ ≤ hessianMeasure k b)
include hk hn ho ha hb h₁ h₂

/-- The density inequality (4.10) may fail for at most one index, depending on x. -/
theorem sharp_middle :
    ∀ᵐ z ∂μ.restrict (poles a b), Set.Subsingleton
      {i | density (hessianMeasure k (a ⊔ multiplied b i)) μ z <
        min (density (hessianMeasure k a) μ z)
          (Rescaling.multiplier i ^ k * density (hessianMeasure k b) μ z)} := by
  obtain ⟨I,⟨J⟩⟩ := Domain.canonical (ι := Fin (n-1)) hk hn (by simp; omega) ho
  have C := (local_laws (by omega : 1 ≤ k) (by omega : k ≤ n) ho).1.calculus ho
  exact Domain.sharp hk J C ha hb ho h₁ h₂

theorem maximum_middle : μ ≤ hessianMeasure k (a ⊔ b) := by
  obtain ⟨I,⟨J⟩⟩ := Domain.canonical (ι := Fin (n-1)) hk hn (by simp; omega) ho
  exact maximum_on_domain hk J ho ha hb h₁ h₂

end
end Verified
end Hessian
