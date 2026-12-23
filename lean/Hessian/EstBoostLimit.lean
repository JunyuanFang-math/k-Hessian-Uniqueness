import Hessian.EstBoost
import Hessian.EstSeed

/-! The Sobolev step for general real powers and the starting gradient
bounds. The cutoff and all constants are independent of ε. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ}

private theorem boost_pos_of_dim (hn : 1 < n) : 0 < boost n :=
  div_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr (by exact_mod_cast hn))

theorem powered_sobolev (hk : 2 ≤ k) (hkn : k ≤ n) (p : ℝ) (hp : 1 ≤ p)
    (hr : (p-1) * ((n:ℝ) - k) < n * ((k:ℝ)-1)) (U V : Set (Space n))
    (hU : IsOpen U) (hV : Interior V U) :
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      gradMass 0 (p * boost n) V u ≤ D * gradMass 0 p W u ^ boost n := by
  have hn : 1 < n := hk.trans hkn
  have hb := boost_pos_of_dim hn
  have hp0 := zero_le_one.trans hp
  have hl := loss_strict hk hkn hr
  obtain ⟨W,φ,D,hW,hc,hs,hf,h1,hD,hd⟩ := cutoff_exists hU hV
  obtain ⟨A,hA,hSob⟩ := sobolev_one_dir hn
  let B := D + p*n * (n*D / (1-(p-1)*loss n k))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨W,A * (n*B) ^ boost n,hW,by positivity,fun u hu => ?_⟩
  refine le_of_tendsto_of_tendsto
    (gp_limit_zero hU hV hu.smooth.1 (mul_nonneg hp0 hb.le))
    (((gp_limit_zero hU hW hu.smooth.1 hp0).rpow_const (Or.inr hb.le)).const_mul _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let f := fun x => φ x * gp ε p u x
  have hreg : ContDiff ℝ 1 f := cutoff_regular hU (gp_cd hU hu.smooth.1 hε p)
    hc (hs.trans hW.sub)
  have hsupp : HasCompactSupport f :=
    hW.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left.trans
      (hs.trans subset_closure))
  have hi : Integrable (fun x => |f x| ^ boost n) := by
    have hco := hreg.continuous.abs.rpow_const (p := boost n) (fun _ => Or.inr hb.le)
    exact hco.integrable_of_hasCompactSupport
      ((hsupp.comp_left (g := abs) abs_zero).rpow_const hb.ne')
  have hsum : (∑ i, ∫ x, |dir (basisVec i) f x|) ≤
      (n * B) * ∫ x in W, gp ε p u x := by
    have h (i : Fin n) : (∫ x, |dir (basisVec i) f x|) ≤ B * ∫ x in W, gp ε p u x := by
      simpa only [sub_add_cancel] using power_cutoff_dir hk hkn hU hu.smooth hε
        (sub_nonneg.mpr hp) hr hW hc hs (fun x => (hf x).1) hd i
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  calc
    (∫ x in V, gp ε (p * boost n) u x) = ∫ x in V, |f x| ^ boost n := by
      refine setIntegral_congr_fun hV.isOpen.measurableSet fun x hx => ?_
      simp only [f, h1 x hx, one_mul, abs_of_pos (gp_pos hε p u x)]
      unfold gp
      rw [show p * boost n / 2 = p / 2 * boost n by ring,
        Real.rpow_mul (gs_pos hε u x).le]
    _ ≤ ∫ x, |f x| ^ boost n := setIntegral_le_integral hi
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by
      refine (hSob f hreg hsupp).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) hsum hb.le)
        hA).trans_eq ?_)
      rw [Real.mul_rpow (show 0 ≤ (n:ℝ) * B by positivity)
        (integral_nonneg fun x => (gp_pos hε _ _ x).le), mul_assoc]


theorem grad_boost (hk : 2 ≤ k) (hkn : k ≤ n) : GradBound n k 0 (boost n) := by
  have hn : 1 < n := hk.trans hkn
  have hb := boost_pos_of_dim hn
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  intro U V hU hV
  obtain ⟨W,D,hW,hD,h⟩ := powered_sobolev hk hkn 1 le_rfl
    (by rw [sub_self, zero_mul]; exact mul_pos (by linarith) (sub_pos.mpr hk')) U V hU hV
  obtain ⟨C,hC,hbnd⟩ := grad_one hk hkn U W hU hW
  refine ⟨D * C ^ boost n,by positivity,fun u hu => ?_⟩
  have he := h u hu
  have h₁ := hbnd u hu
  simp only [Nat.cast_zero, zero_add, Real.rpow_one, one_mul] at h₁ he ⊢
  refine he.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (grad_nonneg _ _ _) h₁ hb.le) hD).trans_eq ?_)
  rw [Real.mul_rpow hC (size_nonneg U u), mul_assoc]

/-- Lowering the power after division by a positive scale preserves homogeneity.
The scale may tend to zero when the input vanishes almost everywhere. -/
theorem grad_lower_power {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : GradBound n k 0 q) : GradBound n k 0 p := by
  intro U V hU hV
  obtain ⟨C,hC,h⟩ := hq U V hU hV
  let M := ∫ _ in V, (1:ℝ)
  have hM : 0 ≤ M := integral_nonneg fun _ => zero_le_one
  refine ⟨M+C,add_nonneg hM hC,fun u hu => ?_⟩
  have hq0 := hp.trans hpq
  have hd := (hu.smooth.1.fderiv_of_isOpen (m := 1) hU le_rfl).continuousOn.norm
  have hi (r : ℝ) (hr : 0 ≤ r) :=
    hV.int (hd.rpow_const (p := r) fun _ _ => Or.inr hr)
  have hone := hV.int (continuousOn_const (c := (1:ℝ)))
  have hbase := h u hu
  simp only [gradMass, F, minors, mul_one, Nat.cast_zero, zero_add] at hbase ⊢
  have ht : Tendsto (fun a => (M+C) * a^p) (𝓝[>] (size U u))
      (𝓝 ((M+C) * size U u ^ p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.rpow_const (Or.inr hp)).const_mul _)
  apply ge_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  have ha' : 0 < a := (size_nonneg U u).trans_lt ha
  have hbound : (∫ x in V, ‖fderiv ℝ u x‖^q) / a^q ≤ C :=
    (div_le_iff₀ (Real.rpow_pos_of_pos ha' q)).mpr
      (hbase.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (size_nonneg U u) (le_of_lt ha) hq0) hC))
  have hscale (b : ℝ) (hb : 0 ≤ b) : b^p ≤ (1 + b^q/a^q) * a^p := by
    have hba := div_nonneg hb ha'.le
    have h' : (b/a)^p ≤ 1 + (b/a)^q := by
      rcases le_total (b/a) 1 with h₀ | h₀
      · exact (Real.rpow_le_one hba h₀ hp).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hba _))
      exact (Real.rpow_le_rpow_of_exponent_le h₀ hpq).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [Real.div_rpow hb ha'.le, Real.div_rpow hb ha'.le] at h'
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ha' p)).mp h'
  calc
    _ ≤ ∫ x in V, (1 + ‖fderiv ℝ u x‖^q / a^q) * a^p :=
      integral_mono (hi p hp) ((hone.add ((hi q hq0).div_const _)).mul_const _)
        (fun _ => hscale _ (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_mul_const, integral_add hone ((hi q hq0).div_const (a^q)), integral_div]
      exact mul_le_mul_of_nonneg_right (add_le_add_right hbound _) (Real.rpow_nonneg ha'.le _)

theorem grad_seed (hk : 2 ≤ k) (hkn : k ≤ n) (p : ℝ) (hp : 0 ≤ p)
    (hr : p * ((n:ℝ)-1) < n) : GradBound n k 0 p := by
  by_cases h : p ≤ 1
  · exact grad_lower_power hp h (grad_one hk hkn)
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact grad_lower_power hp ((lt_div_iff₀ (sub_pos.mpr hn)).mpr hr).le (grad_boost hk hkn)

end TW2
