import Hessian.EstCorr
import Hessian.EstConverge
import Hessian.EstTW3Reduce

/-! Weighted convergence in the diagonal case used in Lemma 2.1.
The two approximations and both limiting fields may differ. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {a b : ℕ → FieldOn D} {f g : FieldOn D}

open TW2Bridge
variable {U V : Set (TW2.Space n)} {χ : Point n → ℝ} {δ : ℝ}


theorem weighted_order (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v)) : WeightedOrder k N := by
  intro a b f g _ hg ha hb hn χ hc hs hi δ hd ε hε
  have hO := hD.preimage (coord n).continuous
  have hχ : tsupport (χ ∘ coord n) = coord n ⁻¹' tsupport χ :=
    tsupport_comp_eq_preimage χ (coord n).toHomeomorph
  have hK : IsCompact (tsupport (χ ∘ coord n)) := by
    rw [hχ]
    exact (coord n).toHomeomorph.isCompact_preimage.mpr hs.isCompact
  obtain ⟨V,hV,hVχ⟩ := TW2.inside_window hO hK (hχ.subset.trans (preimage_mono hi))
  obtain ⟨U,hU,hVU⟩ := TW2.inside_window hO hV.compact hV.inside
  have hV' : TW2.Interior V U := ⟨hV.isOpen,hV.compact,hVU⟩
  obtain ⟨C,hC⟩ := corr_comparison hk hkn hD hU hV' hc hs hi hVχ hd ha hn
  let φ := fun i => corr χ δ (a i)
  have hp i := corr_props (ha.admissible i) (ha.cont i) (ha.finite i)
    (fun x => (hn x).trans (ha.limit_le i x)) hc.continuous hs hi hd
  obtain ⟨v,hv,hsmooth,hm,he⟩ := ordered_diagonal hk hkn hD graph hg hb
    (chart_compact hD hV.compact hV.inside) φ (fun i => (hp i).1)
    (fun i => (hp i).2.1) (fun i => (hp i).2.2)
  have hw := chart_smooth hD hv hU
  obtain ⟨hB,hL⟩ := chart_L1 hk hD hg hv hU
  have ht := (TW2.gap_converges hk hkn hU.isOpen hV' _ hw hB hL).const_mul C
  rw [mul_zero] at ht
  obtain ⟨p,hp'⟩ := eventually_atTop.mp (ht.eventually_lt_const (by linarith : 0 < ε/3))
  obtain ⟨m,hm'⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop p.1,eventually_ge_atTop p.2,eventually_ge_atTop m,
    tol_zero.eventually_lt_const (by linarith : 0 < ε/3)] with i hi hi' hi'' ht'
  intro l hil
  have hle (x) (hx : x ∈ V) : v l (coord n x) ≤ v i (coord n x) := by
    apply hm ⟨coord n x,hV.sub hx⟩ _ hil
    simpa [chart] using subset_closure hx
  have h := hC i _ _ (hsmooth i) (hsmooth l) (hm' i hi'').1 (hm' l (hi''.trans hil)).1 hle
  have hsmall := hp' (i,l) ⟨hi,hi'.trans hil⟩
  have h₁ := (abs_le.mp (he l i hil)).1
  have h₂ := (abs_le.mp (he i i le_rfl)).2
  change (∫ x, φ i x ∂N (b l)) ≤ (∫ x, φ i x ∂N (b i)) + ε
  dsimp only [φ] at h₁ h₂ ⊢
  dsimp only at hsmall
  linarith only [h,hsmall,h₁,h₂,ht',tol_anti.antitone hil]

theorem weighted_limit (hk : 1 ≤ k) (hkn : k ≤ n) (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v)) : TW3 k N :=
  TW3_of_lower hD graph (TW3_lower_of_order hD graph (weighted_order hk hkn hD graph))

end Hessian.Locality
