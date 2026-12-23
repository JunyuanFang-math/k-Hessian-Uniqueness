import Hessian.ConvolvedCone
import Hessian.IntegrationPatch
import Hessian.MixedCone
import Hessian.SmoothIBPPath

/-! Lemma 2.2 for individual Hessian measures. The only graphs required are
those of the fields in the statement. The last results specialize this to a
single operator on the admissible class. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Integration

variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (G : ∀ {u}, Phi k u → HasHessian k u (M u))
    {a b : FieldOn Ω} {K D : Set Ω} {μa μb μψ : Measure Ω}

private def smooth (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    IntegrationLimit.Smoothing k Ω := by
  let _ := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  exact Mollification.smoothing hΩ E (Mollification.cone_reg hkn hΩ E)

include hk hkn in
private theorem coefficients : IntegrationLimit.Linearization n k :=
  SmoothIBP.linearization hk (ConeAddition.mixed hkn)

include hk hkn hΩ

/-- Compact-set equality of Hessian masses. -/
theorem graphCompactBalance (ha : HasHessian k a μa) (hb : HasHessian k b μb)
    (K : Set Ω) (hK : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) : μa K = μb K :=
  IntegrationLimit.balance (smooth hkn hΩ) (coefficients hk hkn) hΩ ha hb K hK he

/-- Compact-set inequality for continuous admissible tests of any sign. -/
theorem graphCompactWeighted (ha : HasHessian k a μa) (hb : HasHessian k b μb)
    (hab : a ≤ b)
    (hK : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : HasHessian k (liftField ψ) μψ) :
    (∫ x in K, ψ x ∂μa) ≤ ∫ x in K, ψ x ∂μb :=
  IntegrationLimit.weighted (smooth hkn hΩ) (coefficients hk hkn) hΩ ha hb hab hK he hc ht

/-- Lemma 2.2, (2.3), on any measurable set containing K. -/
theorem graphBalance (ha : HasHessian k a μa) (hb : HasHessian k b μb)
    (hK : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) (hD : MeasurableSet D) (hKD : K ⊆ D) :
    μa D = μb D :=
  IntegrationLimit.patchBalance (smooth hkn hΩ) (coefficients hk hkn) hΩ
    ha hb hK he hD hKD

/-- Lemma 2.2, (2.4), on an arbitrary relatively compact open neighborhood. -/
theorem graphWeighted (ha : HasHessian k a μa) (hb : HasHessian k b μb)
    (hab : a ≤ b)
    (hK : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    (hD : IsOpen D) (hKD : K ⊆ D) (hcl : IsCompact (closure D))
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : HasHessian k (liftField ψ) μψ) :
    (∫ x in D, ψ x ∂μa) ≤ ∫ x in D, ψ x ∂μb :=
  IntegrationLimit.patchWeighted (smooth hkn hΩ) (coefficients hk hkn) hΩ
    ha hb hab hK he hD hKD hcl hc ht

include G

/-- Compact-set equality of Hessian masses. -/
theorem balance (ha : Phi k a) (hb : Phi k b) (K : Set Ω) (hK : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) : M a K = M b K :=
  graphCompactBalance hk hkn hΩ (G ha) (G hb) K hK he

/-- Compact-set inequality for continuous admissible tests of any sign. -/
theorem weighted (ha : Phi k a) (hb : Phi k b) (hab : a ≤ b)
    (hK : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : Phi k (liftField ψ)) :
    (∫ x in K, ψ x ∂M a) ≤ ∫ x in K, ψ x ∂M b :=
  graphCompactWeighted hk hkn hΩ (G ha) (G hb) hab hK he hc (G ht)

/-- Lemma 2.2, (2.3), on any measurable set containing K. -/
theorem patchBalance (ha : Phi k a) (hb : Phi k b) (hK : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) (hD : MeasurableSet D) (hKD : K ⊆ D) :
    M a D = M b D :=
  graphBalance hk hkn hΩ (G ha) (G hb) hK he hD hKD

/-- Lemma 2.2, (2.4), on an arbitrary relatively compact open neighborhood. -/
theorem patchWeighted (ha : Phi k a) (hb : Phi k b) (hab : a ≤ b)
    (hK : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    (hD : IsOpen D) (hKD : K ⊆ D) (hcl : IsCompact (closure D))
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : Phi k (liftField ψ)) :
    (∫ x in D, ψ x ∂M a) ≤ ∫ x in D, ψ x ∂M b :=
  graphWeighted hk hkn hΩ (G ha) (G hb) hab hK he hD hKD hcl hc (G ht)

/-- The specialization for the boundary argument in Lemma 5.1. -/
theorem weightedOrder : Boundary.WeightedOrder k Ω M :=
  IntegrationLimit.weightedOrder (smooth hkn hΩ) (coefficients hk hkn) hΩ G

/-- Derive both integration inputs used in the original manuscript API. -/
theorem laws
    (locality : Locality.Background k Ω M)
    (continuity : ∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
      LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u))
    (reps : ∀ {u v}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v)
    (addition : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
      ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
      M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)) :
    Manuscript.LocalLaws k Ω M ∧ Boundary.WeightedOrder k Ω M :=
  ⟨⟨locality,G,continuity,reps,addition,balance hk hkn hΩ G⟩,weightedOrder hk hkn hΩ G⟩

end Hessian.Integration
