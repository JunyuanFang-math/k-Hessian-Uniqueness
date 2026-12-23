import Hessian.ConeIntegral
import Mathlib.Analysis.LocallyConvex.Separation

/-! The closed Hessian cone can be tested against its strictly elliptic
dual elements. The separating functional is symmetrized before using
the rank-one directions to check positive semidefiniteness. -/
open Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ}

/-- On symmetric matrices the trace pairing represents any linear functional. -/
private theorem trace_rep (f : Mat n →L[ℝ] ℝ) :
    ∃ B : Mat n, B.IsSymm ∧ ∀ C : Mat n, C.IsSymm → (B * C).trace = f C := by
  let D : Mat n := Matrix.of fun i j => f (Matrix.single j i (1 : ℝ))
  have hd (C : Mat n) : (D * C).trace = f C := by
    rw [trace_mul_comm, matrix_eq_sum_single C]
    simp only [Matrix.sum_mul, trace_sum, trace_single_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change C i j • f (Matrix.single i j (1 : ℝ)) = _
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hsym : (D + Dᵀ).IsSymm := by
    rw [IsSymm, transpose_add, transpose_transpose, add_comm]
  refine ⟨(2 : ℝ)⁻¹ • (D + Dᵀ), hsym.smul _, fun C hC => ?_⟩
  have ht : (Dᵀ * C).trace = (D * C).trace := by
    rw [← trace_transpose (Dᵀ * C), transpose_mul, transpose_transpose, hC.eq, trace_mul_comm]
  rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, ht, hd, smul_eq_mul]
  ring

/-- Strictly positive definite matrices in the dual cone suffice. -/
theorem cone_of_elliptic (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Mat n} (hs : A.IsSymm)
    (h : ∀ B : Mat n, B.PosDef →
      (∀ C : Mat n, C.IsSymm → closedCone k C → 0 ≤ (B * C).trace) →
      0 ≤ (B * A).trace) : closedCone k A := by
  let _ : LocallyConvexSpace ℝ (Mat n) := NormedSpace.toLocallyConvexSpace
  by_contra hA
  have ha : ¬ Chain.Admissible k A := fun hc => hA hc.2
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_point_closed
    (ConeIntegral.convex hkn) (ConeIntegral.closed hkn) ha
  have hu0 : u < 0 := by
    have h0 : Chain.Admissible k (0 : Mat n) := by
      simpa using Chain.rank_admissible k (0 : Point n)
    simpa using hu 0 h0
  have hn (C : Mat n) (hc : Chain.Admissible k C) : 0 ≤ f C := by
    by_contra! hneg
    have h' := hu _ (hc.smul (div_nonneg_of_nonpos hu0.le hneg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h'
    exact lt_irrefl _ h'
  obtain ⟨B, hb, hpair⟩ := trace_rep f
  have hpos : B.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hb, fun x => ?_⟩
    have hx := Chain.rank_admissible k x
    have hx0 := hn _ hx
    rw [← hpair _ hx.1, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hx0
    simpa using hx0
  obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt (neg_pos.mpr (hf.trans hu0)) A.trace
  have hdef : (B + ε • (1 : Mat n)).PosDef :=
    PosDef.posSemidef_add hpos (PosDef.one.smul hε)
  have hdual (C : Mat n) (hc : C.IsSymm) (hc' : closedCone k C) :
      0 ≤ ((B + ε • (1 : Mat n)) * C).trace := by
    have ht := hc' 1 le_rfl hk
    rw [Sigma.sigma_one] at ht
    rw [Matrix.add_mul, Matrix.smul_mul, one_mul, trace_add, trace_smul, smul_eq_mul, hpair C hc]
    exact add_nonneg (hn C ⟨hc.eq,hc'⟩) (mul_nonneg hε.le ht)
  have hh := h _ hdef hdual
  rw [Matrix.add_mul, Matrix.smul_mul, one_mul, trace_add, trace_smul, smul_eq_mul, hpair A hs] at hh
  linarith

end Hessian.Approx
