import StabilityInterior
import StabilityLinear

/-! Stability in Theorem 1.4 on bounded k-hyperconvex domains.
We construct the solution for a datum obtained as the local weak limit
of a sequence of Hessian measures with bounded masses. The theorem
about existence for a prescribed arbitrary datum is separate. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {s : ℕ → FieldOn Ω} {u : FieldOn Ω}
    {μ : Measure Ω}

private theorem sign_limit (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hs : ∀ i, BoundaryClass k (hessianMeasure k) (s i)) (hu : Phi k u)
    (hl : LocalL1 (dx Ω) s u) : u ≤ 0 := by
  let _ := ho.1.locallyCompactSpace
  apply Approx.representatives hk ho.1 hu (Locality.zero_admissible ho.1)
  obtain ⟨K,hK,hcov⟩ := isSigmaCompact_univ (X := Ω)
  rw [← Measure.restrict_univ (μ := dx Ω),← hcov,ae_restrict_iUnion_iff]
  intro j
  have h : (∫⁻ x in K j, ENNReal.ofReal (u x).toReal ∂dx Ω) ≤ 0 := by
    apply ge_of_tendsto (hl _ (hK j))
    refine Eventually.of_forall fun i => lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
    have hle := EReal.toReal_nonpos (boundary_nonpositive hk hkn ho (hs i) x)
    linarith [neg_le_abs ((s i x).toReal - (u x).toReal)]
  have he := (lintegral_eq_zero_iff hu.upper.measurable.ereal_toReal.ennreal_ofReal).mp
    (nonpos_iff_eq_zero.mp h)
  filter_upwards [he,ae_restrict_of_ae (hessian_graph hk hkn ho.1 hu).finiteAE] with x hx hfin
  exact (EReal.coe_toReal (hu.noTop x) hfin).symm.le.trans
    (EReal.coe_nonpos.mpr (ENNReal.ofReal_eq_zero.mp hx))

/-- All interior and boundary estimates required for stability, with
no assumption about solvability of any auxiliary Dirichlet problem. -/
theorem boundary_compactness (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω) :
    Compactness k Ω (hessianMeasure k) := by
  constructor
  · intro f hf hb
    obtain ⟨d,hd,hm⟩ := hb
    have bound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v, BoundaryClass k (hessianMeasure k) v →
        hessianMeasure k v univ ≤ d → (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ C := by
      rcases hk.eq_or_lt with h|h
      · subst k
        exact linear_bound hkn ho d hd
      · exact stability_bound h hkn ho d hd
    obtain ⟨C,hC,hb'⟩ := bound
    have localB (K : Set Ω) (_ : IsCompact K) : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ i,
        (∫⁻ x in K, ENNReal.ofReal |(f i x).toReal| ∂dx Ω) ≤ D :=
      ⟨C,hC,fun i => (setLIntegral_le_lintegral _ _).trans (hb' _ (hf i) (hm i))⟩
    obtain ⟨φ,hφ,v,hv,ht⟩ := local_compactness hk hkn ho.1 (fun i => (hf i).1) localB
    exact ⟨φ,hφ,v,hv,sign_limit hk hkn ho (fun i => hf (φ i)) hv ht,ht⟩
  · rcases hk.eq_or_lt with h|h
    · subst k
      exact linear_tight hkn ho
    · exact stability_tight h hkn ho

private theorem laws_all (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω) :
    BoundaryLaws k Ω (hessianMeasure k) := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  exact ⟨(Quadratic.tests ho.1 ho.2.2.2.1 hkn C).2,fun hu => boundary_nonpositive hk hkn ho hu,
    fun hu hv => lemma_5_1 hk hkn ho hu ((paperPhi_iff hk hkn ho.1).mpr hv)⟩

/-- Local L¹ compactness and the fixed barriers place each limit in
the boundary class. Testing weak convergence identifies its measure. -/
theorem stability_subsequence (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hs : ∀ i, BoundaryClass k (hessianMeasure k) (s i))
    (hb : MassBound (fun i => hessianMeasure k (s i))) [IsFiniteMeasure μ]
    (hl : ∀ ψ : Ω → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun i => ∫ x, ψ x ∂hessianMeasure k (s i)) atTop (𝓝 (∫ x, ψ x ∂μ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, BoundaryClass k (hessianMeasure k) v ∧
      hessianMeasure k v = μ ∧ GlobalL1 (dx Ω) (s ∘ φ) v := by
  let _ := ho.1.locallyCompactSpace
  have A := boundary_compactness hk hkn ho
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  obtain ⟨φ,hφ,v,hv,hv0,ht⟩ := A.interior s hs hb
  obtain ⟨d,hd,hb'⟩ := hb
  have hsub (i : ℕ) : BoundaryClass k (hessianMeasure k) ((s ∘ φ) i) := hs _
  have hm (i : ℕ) : hessianMeasure k ((s ∘ φ) i) univ ≤ d := hb' _
  have hvb := boundary_closed C (laws_all hk hkn ho) ho hsub hv hv0 ht ⟨d,hd,hm⟩
  have hweak := C.continuity (fun i => (hsub i).1) hv ht
  have := boundary_finite C hvb
  refine ⟨φ,hφ,v,hvb,?_,local_to_global A hsub hvb ht hd hm (hweak.massBound hm)⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro ψ
  exact tendsto_nhds_unique (continuous_tests hk hkn ho.1 (fun i => (hsub i).1) hv ht
    ψ.continuous ψ.hasCompactSupport)
    ((hl ψ ψ.continuous ψ.hasCompactSupport).comp hφ.tendsto_atTop)

/-- The stability assertion of Theorem 1.4 with local weak convergence
expressed by real continuous compactly supported test functions. -/
theorem stability_1_3 (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hs : ∀ i, BoundaryClass k (hessianMeasure k) (s i))
    (hb : MassBound (fun i => hessianMeasure k (s i))) [IsFiniteMeasure μ]
    (hl : ∀ ψ : Ω → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun i => ∫ x, ψ x ∂hessianMeasure k (s i)) atTop (𝓝 (∫ x, ψ x ∂μ))) :
    ∃ u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ ∧
      (∀ v, BoundaryClass k (hessianMeasure k) v → hessianMeasure k v = μ → v = u) ∧
      GlobalL1 (dx Ω) s u := by
  obtain ⟨_,_,u,hu,he,_⟩ := stability_subsequence hk hkn ho hs hb hl
  have uniq (v) (hv : BoundaryClass k (hessianMeasure k) v) (hvμ : hessianMeasure k v = μ) :
      v = u := unique_via_capacity hk hkn ho hv hu (hvμ.trans he.symm)
  refine ⟨u,hu,he,uniq,?_⟩
  unfold GlobalL1
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨d,hd,hm⟩ := hb
  obtain ⟨φ,_,v,hv,hvμ,ht⟩ := stability_subsequence hk hkn ho (s := s ∘ ψ)
    (fun i => hs _) ⟨d,hd,fun i => hm _⟩ (μ := μ)
    (fun f hfc hfs => (hl f hfc hfs).comp hψ)
  have hvu := uniq v hv hvμ
  subst v
  exact ⟨φ,ht⟩

/-- The same result for the portmanteau formulation used in Model. -/
theorem stability_all (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hs : ∀ i, BoundaryClass k (hessianMeasure k) (s i))
    (hu : BoundaryClass k (hessianMeasure k) u)
    (hb : MassBound (fun i => hessianMeasure k (s i)))
    (hl : LocalWeak (fun i => hessianMeasure k (s i)) (hessianMeasure k u)) :
    GlobalL1 (dx Ω) s u := by
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have := boundary_finite C hu
  obtain ⟨v,_,_,uniq,ht⟩ := stability_1_3 hk hkn ho hs hb (μ := hessianMeasure k u)
    (fun _ hc hs' => hl.tendsto_signed (fun i => (C.graph (hs i).1).radon.1) hc hs')
  rwa [uniq u hu rfl]

-- Current manuscript number, with the original declaration retained.
alias Paper.stability_1_4 := stability_1_3

end Hessian.Verified
