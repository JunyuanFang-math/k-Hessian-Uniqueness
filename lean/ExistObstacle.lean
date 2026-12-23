import ExistObstacleLower

/-! The constrained problem on all of Rⁿ. The envelope inherits the
semiconcavity bound of the obstacle. On each open subset of the free set
it solves the unit-density equation in the viscosity sense. -/
open Filter Topology Set
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ}

/-- Any smooth subsolution below the obstacle can be used as a lower
barrier. No differentiability of the obstacle is required. -/
theorem obstacle_solution (hk : 1 ≤ k) (hkn : k ≤ n) (O b : Point n → ℝ) (C : ℝ)
    (hO : Continuous O) (hsemi : ∀ x h, O (x+h) + O (x-h) - 2*O x ≤ C*‖h‖^2)
    (hb : ContDiff ℝ 2 b) (hle : b ≤ O)
    (hbk : ∀ x, Chain.Admissible k (hessian b x) ∧ 1 ≤ F k b x) :
    ∃ u : Point n → ℝ, Continuous u ∧ b ≤ u ∧ u ≤ O ∧
      (∀ x h, u (x+h) + u (x-h) - 2*u x ≤ C*‖h‖^2) ∧
      (∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
        Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x) ∧
      (∀ x, u x < O x → ∀ φ, ContDiffAt ℝ 2 φ x → IsLocalMin (u-φ) x →
        Chain.Admissible k (hessian φ x) → F k φ x ≤ 1) := by
  have h : Obstacle.Competitor k O b :=
    ⟨hb.continuous,hle,fun x => ⟨b,hb.contDiffAt,hbk x,rfl,Eventually.of_forall fun _ => le_rfl⟩⟩
  have hm : Obstacle.Mean n k := Obstacle.mean_law hk hkn
  exact ⟨Obstacle.roof k O,Obstacle.roof_continuous h hm hsemi,h.below,Obstacle.roof_le h,
    Obstacle.semiconcave h hm hsemi,Obstacle.upper hk hkn h,Obstacle.lower hkn h hO⟩

/-- The upper test condition in the obstacle problem implies admissibility
after restriction to any open coordinate domain. -/
theorem obstacle_phi (hk : 1 ≤ k) (hkn : k ≤ n) {u : Point n → ℝ} (hu : Continuous u)
    (ht : ∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
      Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x)
    {D : Set (Point n)} (ho : IsOpen D) :
    Phi k (liftField fun x : D => u x.val) := by
  apply (paperPhi_iff hk hkn ho).mp
  refine ⟨(continuous_coe_real_ereal.comp (hu.comp continuous_subtype_val)).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,fun x => ⟨x,mem_connectedComponent,EReal.coe_ne_bot _⟩,?_⟩
  intro x φ hφ he hle
  apply (ht x.val φ hφ ?_).1.2
  have he' : u x.val = φ x.val := EReal.coe_eq_coe_iff.mp he
  change ∀ᶠ z in 𝓝 x.val, u z - φ z ≤ u x.val - φ x.val
  rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x,eventually_map,he',sub_self]
  exact hle.mono fun _ hz => sub_nonpos.mpr (EReal.coe_le_coe_iff.mp hz)

end Hessian.Verified
