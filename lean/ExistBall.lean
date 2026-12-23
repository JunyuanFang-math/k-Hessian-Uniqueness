import ExistLocalDef

/-! Local replacement on Euclidean balls from classical solvability for
smooth positive data. The coordinate model of Point uses the product norm,
so the balls are taken in Euclidean space before changing coordinates. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω : Set (Point n)}

/-- Classical solvability with smooth data on Euclidean balls. Only
interior C² regularity and convergence to the boundary data are required. -/
def SmoothBalls (n k : ℕ) : Prop :=
  ∀ (a : TW2.Space n) (r : ℝ), 0 < r →
    let D := TW2Bridge.coord n '' ball a r
    ∀ f g : Point n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ x, 0 < f x) →
      ∃ p : Point n → ℝ, ContDiffOn ℝ 2 p D ∧
        (∀ x ∈ D, closedCone k (hessian p x) ∧ F k p x = f x) ∧
        Tendsto (fun y : D => p y.val - g y.val) (cocompact D) (𝓝 0)

/-- The constant approximation identifies the Hessian measure even when
the classical solution is smooth only in the interior. -/
theorem classical_density (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {p f : Point n → ℝ} (hp : ContDiffOn ℝ 2 p Ω)
    (he : ∀ x ∈ Ω, closedCone k (hessian p x) ∧ F k p x = f x) :
    Phi k (liftField (fun x : Ω => p x.val)) ∧
      hessianMeasure k (liftField (fun x : Ω => p x.val)) =
        (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) := by
  let _ := ho.locallyCompactSpace
  have hd (x) (hx : x ∈ Ω) := hp.contDiffAt (ho.mem_nhds hx)
  have ha := Approx.smooth_phi_on hk hkn ho hd (fun x hx => (he x hx).1)
  refine ⟨ha,?_⟩
  have hg := hessian_graph hk hkn ho ha
  have hw := hg.weak (fun _ => p) (by
    constructor
    · intro K _
      simp
    · intro K _
      exact Eventually.of_forall fun _ x _ => ⟨hd _ x.property,(he _ x.property).1⟩)
  have heq : smoothMeasure k Ω p =
      (dx Ω).withDensity (fun x => ENNReal.ofReal (f x.val)) := by
    unfold smoothMeasure
    congr 1
    exact funext fun x => congrArg ENNReal.ofReal (he _ x.property).2
  rw [← heq]
  let _ := hg.radon.1
  let _ : IsFiniteMeasureOnCompacts (smoothMeasure k Ω p) := by
    constructor
    intro K hK
    have h := hw.1 K hK
    rw [limsup_const] at h
    exact h.trans_lt hK.measure_lt_top
  refine hw.unique ?_ hg.radon (Locality.radon_of_compact _)
  exact ⟨fun _ _ => (limsup_const _).le, fun _ _ => (liminf_const _).ge⟩

theorem ball_patch (ho : IsOpen Ω) (x : Ω) :
    ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧ IsCompact (closure R) ∧
      ∃ (a : TW2.Space n) (r : ℝ), 0 < r ∧ patch R = TW2Bridge.coord n '' ball a r := by
  let e := TW2Bridge.coord n
  let a := e.symm x.val
  have ha : e a = x.val := e.apply_symm_apply _
  have hx : a ∈ e ⁻¹' Ω := show e a ∈ Ω from ha.symm ▸ x.property
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((ho.preimage e.continuous).mem_nhds hx)
  let D := e '' ball a r
  let K := e '' closedBall a r
  have hD : IsOpen D := e.isOpenMap _ isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall a r).image e.continuous
  have hKΩ : K ⊆ Ω := image_subset_iff.mpr hsub
  have hDK : D ⊆ K := image_mono ball_subset_closedBall
  let R := (Subtype.val : Ω → Point n) ⁻¹' D
  have hr' : IsOpen R := hD.preimage continuous_subtype_val
  have hK' : IsCompact ((Subtype.val : Ω → Point n) ⁻¹' K) := by
    rwa [IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hKΩ]
  refine ⟨R,⟨a,mem_ball_self hr,ha⟩,hr',hK'.of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono hDK) hK'.isClosed),a,r,hr,?_⟩
  rw [patch,hr'.interior_eq,Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right (hDK.trans hKΩ)]

/-- Classical ball solvability supplies the local input around every
point of the original domain. -/
theorem smooth_balls_local (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : SmoothBalls n k) :
    ∀ x : Ω, ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧ IsCompact (closure R) ∧
      PositiveDirichlet k (patch R) := by
  intro x
  obtain ⟨R,hx,hR,hc,a,r,hr,he⟩ := ball_patch ho.1 x
  refine ⟨R,hx,hR,hc,?_⟩
  rw [he]
  intro f g hf hg hpos
  obtain ⟨p,hp,hpk,ht⟩ := h a r hr f g hf hg hpos
  obtain ⟨ha,hm⟩ := classical_density hk hkn ((TW2Bridge.coord n).isOpenMap _ isOpen_ball) hp hpk
  exact ⟨_,hp.continuousOn.domRestrict,ha,hm,ht⟩

end Hessian.Verified
