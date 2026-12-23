import Hessian.Quadratic
import Hessian.UnitProjectionRatio

/-! A uniform interior cone bound for compressed Hessians. -/
open Matrix Filter Topology Polynomial
noncomputable section
namespace Hessian.Reg.Perron
variable {n k j : ℕ} {B : Mat n}

private theorem shift_series (hj : j ≤ n) (B : Mat n) (t : ℝ) :
    sigma j (B + t • 1) =
      ∑ i ∈ Finset.range (j+1),
        ((i + (n-j)).choose (n-j) : ℝ) * sigma (j-i) B * t^i := by
  have hshift : -(B + t • 1) = -B - scalar (Fin n) t := by
    rw [neg_add, smul_one_eq_diagonal, scalar_apply, sub_eq_add_neg]
  rw [Sigma.sigma_eq, Sigma.sigma_charpoly _ (by simpa), hshift,
    charpoly_sub_scalar, ← taylor_apply, taylor_coeff, eval_eq_sum_range, natDegree_hasseDeriv,
    charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.sub_sub_self hj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hasseDeriv_coeff, Sigma.sigma_eq, Sigma.sigma_charpoly _ (by simpa using
    (show j - i ≤ n by omega)), Fintype.card_fin, show n - (j-i) = i + (n-j) by omega]

private def loss (n j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, ((i + 1 + (n-j)).choose (n-j) : ℝ) * t^(i+1)

private theorem loss_small (n k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ Finset.Icc 1 k, loss n j t < 1 := by
  apply (eventually_all_finset _).mpr
  intro j _
  have hc : Continuous (loss n j) := by
    unfold loss
    fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by simp [loss])

private theorem shift_pos (hjk : j ≤ k) (hkn : k ≤ n)
    (h : ∀ i : ℕ, i < k → sigma i B ≤ sigma (i+1) B)
    {t : ℝ} (ht : 0 ≤ t) (hs : loss n j t < 1) :
    0 < sigma j (B - t • 1) := by
  have hmono : ∀ i l : ℕ, i ≤ l → l ≤ k → sigma i B ≤ sigma l B := by
    intro i l hil hl
    induction l, hil using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih (by omega)).trans (h m hl)
  have hpos (i : ℕ) (hi : i ≤ k) : 0 < sigma i B := by
    have hle := hmono 0 i (Nat.zero_le _) hi
    rw [Sigma.sigma_eq,Sigma.sigma_zero] at hle
    exact zero_lt_one.trans_le hle
  rw [sub_eq_add_neg,←neg_smul,shift_series (hjk.trans hkn),Finset.sum_range_succ']
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
  have hp := mul_pos (sub_pos.mpr hs) (hpos j hjk)
  rw [sub_mul, one_mul, sub_pos] at hp
  rw [add_comm, ← sub_neg_eq_add, sub_pos]
  apply lt_of_le_of_lt _ hp
  unfold loss
  rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := hmono (j-(i+1)) j (by omega) hjk
  let b : ℝ := ((i+1+(n-j)).choose (n-j) : ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  apply (neg_le_abs _).trans
  rw [abs_mul, abs_mul,abs_of_nonneg hb,
    abs_of_pos (hpos _ (by omega)),abs_pow,abs_neg,abs_of_nonneg ht]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- For any unit vector e with A[e,e] ≤ −1, the compression to eᗮ stays
strictly k-admissible after subtracting εI. The same ε works for every
admissible A, without an upper bound for its norm. -/
theorem projection_margin (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Mat n, Chain.Admissible k A → ∀ e : Point n,
      e ⬝ᵥ e = 1 → e ⬝ᵥ (A *ᵥ e) ≤ -1 →
      let P := 1 - vecMulVec e e
      Chain.Admissible k (P * A * P - ε • 1) ∧ 0 < sigma k (P * A * P - ε • 1) := by
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and
    ((loss_small n k).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  change 0 < t at ht
  refine ⟨t,ht,fun A ha e he hd => ?_⟩
  intro P
  obtain ⟨hb,hr⟩ := compression_ratio hkn ha he hd
  have hp (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :=
    shift_pos hjk hkn hr ht.le (h j (Finset.mem_Icc.mpr ⟨hj,hjk⟩))
  exact ⟨⟨by rw [transpose_sub, transpose_smul, transpose_one, show (P*A*P)ᵀ = P*A*P from hb.1],
    fun j hj hjk => (hp j hj hjk).le⟩,hp k hk le_rfl⟩

/-- The normalized margin applied at scale D. The size of the scalar
error δ can be any real number at most εD. -/
theorem projection_scaled (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Mat n, Chain.Admissible k A → ∀ e : Point n,
      e ⬝ᵥ e = 1 → ∀ D δ : ℝ, 0 < D → e ⬝ᵥ (A *ᵥ e) ≤ -D → δ ≤ ε * D →
      let P := 1 - vecMulVec e e
      Chain.Admissible k (P * A * P - δ • 1) ∧ 0 < sigma k (P * A * P - δ • 1) := by
  obtain ⟨ε,hε,h⟩ := projection_margin hk hkn
  refine ⟨ε,hε,fun A ha e he D δ hD heA hδ => ?_⟩
  intro P
  have hl : e ⬝ᵥ ((D⁻¹ • A) *ᵥ e) ≤ -1 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hD, mul_neg_one]
    exact heA
  obtain ⟨hc,hc'⟩ := h _ (ha.smul (inv_nonneg.mpr hD.le)) e he hl
  let B := P * (D⁻¹ • A) * P - ε • 1
  have hd : Chain.Admissible k ((ε*D - δ) • (1 : Mat n)) := by
    apply Chain.Admissible.smul _ (sub_nonneg.mpr hδ)
    refine ⟨transpose_one, fun j _ _ => ?_⟩
    rw [Quadratic.sigma_one]
    positivity
  have hs : D • B + (ε*D - δ) • (1 : Mat n) = P * A * P - δ • 1 := by
    unfold B
    rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ hD.ne',smul_smul,
      mul_comm D ε, sub_smul]
    abel
  rw [← hs]
  exact ⟨(hc.smul hD.le).add hd (ConeAddition.mixed hkn),
    (add_pos_of_pos_of_nonneg (by rw [Chain.sigma_smul]; exact mul_pos (pow_pos hD _) hc')
      (hd.2 _ hk le_rfl)).trans_le
      (ConeAddition.mixed hkn _ _ (hc.smul hD.le) hd k hk le_rfl)⟩

end Hessian.Reg.Perron
