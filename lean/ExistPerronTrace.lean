import ExistWeakUnitDef
import Hessian.UnitPerron

/-! The viscosity Perron envelope is continuous, admissible and has the
required boundary trace. Only its interior Hessian measure needs to be
identified to recover the normalized Dirichlet problem. -/
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Verified
open ClassicalBounds Conditional Reg Reg.Perron TW2Bridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "B" => (plane ι ⁻¹' ball 0 1)

/-- A continuous viscosity subsolution satisfies all the admissibility
tests in the original Euclidean coordinates. -/
theorem perron_sub_phi (hk : 1 ≤ k) (hkn : k ≤ N) {w : Y → ℝ}
    (hw : ContinuousOn w (closedBall 0 1)) (hs : Sub k w) :
    Phi k (liftField fun x : B => w (plane ι x.val)) := by
  let e := plane ι
  have ho : IsOpen B := isOpen_ball.preimage e.continuous
  have hc : Continuous (fun x : B => w (e x.val)) :=
    hw.comp_continuous (e.continuous.comp continuous_subtype_val)
      (fun x => ball_subset_closedBall x.property)
  apply (paperPhi_iff hk hkn ho).mp
  refine ⟨(continuous_coe_real_ereal.comp hc).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,fun x => ⟨x,mem_connectedComponent,EReal.coe_ne_bot _⟩,?_⟩
  intro x φ hφ he hut
  let g := φ ∘ e.symm
  have hg : ContDiffAt ℝ 2 g (e x.val) :=
    (show ContDiffAt ℝ 2 φ (e.symm (e x.val)) by simpa using hφ).comp _ e.symm.contDiff.contDiffAt
  have heq : w (e x.val) = g (e x.val) := by
    rw [show g (e x.val) = φ x.val by simp [g]]
    exact EReal.coe_eq_coe_iff.mp he
  have hu : ∀ᶠ y in 𝓝 x.val, w (e y) ≤ φ y := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x,eventually_map]
    exact hut.mono fun _ hy => EReal.coe_le_coe_iff.mp hy
  have hlim : Tendsto e.symm (𝓝 (e x.val)) (𝓝 x.val) := by
    simpa using e.symm.continuous.continuousAt.tendsto (x := e x.val)
  have hm : IsLocalMax (w-g) (e x.val) := by
    change ∀ᶠ z in 𝓝 (e x.val), w z - g z ≤ w (e x.val) - g (e x.val)
    filter_upwards [hlim.eventually hu] with z hz
    rw [heq,sub_self]
    rw [e.apply_symm_apply] at hz
    exact sub_nonpos.mpr hz
  have ha := (hs (e x.val) x.property g hg hm).1.2
  have hic : g ∘ plane ι = φ := funext fun y => by simp [g,e]
  rw [← hic, plane_d2]
  exact ha

omit [DecidableEq ι] in
private theorem perron_collar {w : Y → ℝ} {g : Point N → ℝ}
    (hw : ContinuousOn w (closedBall 0 1)) (hg : Continuous g)
    (ht : ∀ x ∈ sphere (0 : Y) 1, w x = g ((plane ι).symm x)) :
    Tendsto (fun x : B => w (plane ι x.val) - g x.val) (cocompact B) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := plane ι
  let D := e ⁻¹' closedBall 0 1
  let K := {x | x ∈ D ∧ ε ≤ |w (e x) - g x|}
  have hc : IsCompact D := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 1)
  have hw' : ContinuousOn (w ∘ e) D :=
    hw.comp e.continuous.continuousOn (fun _ h => h)
  have hs : IsClosed K := hc.isClosed.isClosed_le continuousOn_const
    (hw'.sub hg.continuousOn).abs
  have hK : IsCompact K := hc.of_isClosed_subset hs (fun _ h => h.1)
  have hi : K ⊆ B := by
    intro x hx
    have hx' : dist (e x) 0 ≤ 1 := hx.1
    refine lt_of_le_of_ne hx' fun he => ?_
    have hb := ht (e x) he
    have hd : ε ≤ |w (e x) - g x| := hx.2
    rw [hb,show (plane ι).symm (e x) = x from e.symm_apply_apply x,sub_self,abs_zero] at hd
    exact hε.not_ge hd
  apply mem_cocompact.mpr
  refine ⟨(Subtype.val : B → Point N) ⁻¹' K,?_,?_⟩
  · rwa [IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hi]
  · intro x hx
    change dist (w (e x.val) - g x.val) 0 < ε
    rw [Real.dist_eq,sub_zero]
    exact lt_of_not_ge fun h => hx ⟨ball_subset_closedBall x.property,h⟩

/-- The particular continuous candidate built by the normalized Perron construction. -/
def perronCandidate (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (g : Point (Fintype.card (Unit ⊕ ι)) → ℝ) (x : plane ι ⁻¹' ball 0 1) : ℝ :=
  envelope k (g ∘ (plane ι).symm) (plane ι x.val)

theorem perron_trace (hk : 1 ≤ k) (hkn : k ≤ N)
    {g : Point N → ℝ} {l : ℕ} (hg : g ∈ Poisson.P N l) :
    Continuous (perronCandidate ι k g) ∧ Phi k (liftField (perronCandidate ι k g)) ∧
    Tendsto (fun x => perronCandidate ι k g x - g x.val) (cocompact B) (𝓝 0) := by
  have hg' : ContDiff ℝ ∞ g := (Poisson.analytic hg).contDiff
  have h := (Reg.Perron.dirichlet hk hkn (hg'.comp (plane ι).symm.contDiff)).1
  exact ⟨h.1.comp_continuous ((plane ι).continuous.comp continuous_subtype_val)
    (fun x : B => ball_subset_closedBall x.property),perron_sub_phi hk hkn h.1 h.2.1,
    perron_collar h.1 hg'.continuous h.2.2.2⟩

/-- Measure identification only for this specific envelope, for polynomial traces. -/
def PerronMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop :=
  ∀ g : Point (Fintype.card (Unit ⊕ ι)) → ℝ, ∀ l : ℕ, g ∈ Poisson.P _ l →
    hessianMeasure k (liftField (perronCandidate ι k g)) = dx (plane ι ⁻¹' ball 0 1)

private theorem one_unit_chart (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : N = n) (hm : PerronMeasure ι k) : OneUnit n k := by
  subst n
  have he : coord N '' ball 0 1 = B := by
    ext x
    obtain ⟨y,rfl⟩ := (coord N).surjective x
    rw [(coord N).injective.mem_set_image,mem_preimage,mem_ball,mem_ball,
      dist_zero_right,dist_zero_right]
    simp [plane]
  unfold OneUnit
  rw [he]
  intro D g l hg
  obtain ⟨hc,hp,ht⟩ := perron_trace (ι := ι) hk hkn hg
  exact ⟨_,hc,hp,hm g l hg,ht⟩

theorem one_unit_of_perron (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : PerronMeasure (Fin (n-1)) k) : OneUnit n k :=
  one_unit_chart hk hkn (by simp; omega) hm

end Hessian.Verified
