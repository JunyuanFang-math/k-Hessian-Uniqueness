import Hessian.LipMajorScalar

/-! An affine upper test for the projected cost. We normalize distances by
the local scale Rχ(x), then use the tangent estimate for the scalar penalty. -/
open Metric Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Hessian.Reg.Perron
open Conditional
namespace Major

variable {ι : Type*} [Fintype ι]
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

private def slope (x : Y) (R L : ℝ) : Y →L[ℝ] ℝ := (2 / (R*L)) • innerSL ℝ x
private def radial (e : Y) (L : ℝ) : Y →L[ℝ] ℝ := L⁻¹ • innerSL ℝ e
private def drop (x : Y) (R L : ℝ) (v : Y) := slope x R L v + ‖v‖^2 / (R*L)

private theorem relative {R L : ℝ} {x : Y} (hR : 0 < R) (hL : 0 < L)
    (he : L = R * chi R x) (z : Y) :
    chi R z = chi R x * (1 - drop x R L (z-x)) := by
  have hnorm := norm_add_sq_real x (z-x)
  rw [add_sub_cancel] at hnorm
  simp only [drop,slope,smul_apply,smul_eq_mul,innerSL_apply_apply]
  have heq : chi R x = L/R := by rw [he,mul_div_cancel_left₀ _ hR.ne']
  rw [heq,chi,hnorm]
  unfold chi at he
  field_simp at he ⊢
  linarith

private theorem radial_le {L : ℝ} (hL : 0 < L) {e : Y} (he : ‖e‖ = 1) (v : Y) :
    |radial e L v| ≤ ‖v‖ / L := by
  simp only [radial,smul_apply,smul_eq_mul,innerSL_apply_apply,inv_mul_eq_div,
    abs_div,abs_of_pos hL]
  exact div_le_div_of_nonneg_right (by simpa [he] using abs_real_inner_le_norm e v) hL.le

private theorem slope_le {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {x : Y} (hx : ‖x‖ < R)
    (v : Y) : |slope x R L v| ≤ 2*(‖v‖/L) := by
  have ht : 0 ≤ 2 / (R*L) := by positivity
  simp only [slope,smul_apply,smul_eq_mul,innerSL_apply_apply,abs_mul,abs_of_nonneg ht]
  calc
    _ ≤ 2 / (R*L)*(R*‖v‖) := mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))) ht
    _ = _ := by field_simp

private theorem drop_le {R L : ℝ} (hL : 0 < L) (hle : L ≤ R) (x v : Y) :
    slope x R L v ≤ drop x R L v ∧ drop x R L v - slope x R L v ≤ (‖v‖/L)^2 := by
  have hR := hL.trans_le hle
  rw [drop, add_sub_cancel_left,div_pow]
  exact ⟨le_add_of_nonneg_right (by positivity),
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)⟩

private theorem price {R L M J d : ℝ} {x z e : Y} (hR : 0 < R) (hL : 0 < L)
    (he : L = R * chi R x) (hM : 0 < weight R M x)
    (hδ : drop x R L (z-x) ≤ 1/2) :
    cost R M J z (d - ⟪e,z-x⟫_ℝ) =
      let δ := drop x R L (z-x)
      let t := d/L - radial e L (z-x)
      weight R M x * L * (max (t/2) (t-J*t^2/(1-δ)) / (1-δ)^(N+2)) := by
  dsimp only
  let δ := drop x R L (z-x)
  have hp : 0 < 1-δ := by unfold δ; linarith
  have hW : weight R M z = weight R M x / (1-δ)^(N+2) := by
    rw [weight,weight,relative hR hL he z,mul_pow,div_mul_eq_div_div]
  have hT : R*chi R z = L * (1-δ) := by
    rw [relative hR hL he z,← mul_assoc,← he]
  have hmul (a b : ℝ) :
      weight R M x * L * (max a b / (1-δ)^(N+2)) =
        max ((weight R M x * L / (1-δ)^(N+2)) * a)
          ((weight R M x * L / (1-δ)^(N+2)) * b) := by
    rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ weight R M x * L / (1-δ)^(N+2))]
    ring
  rw [hmul,cost,bend,hW,hT,show drop x R L (z-x) = δ from rfl]
  simp only [radial,smul_apply,smul_eq_mul,innerSL_apply_apply,inv_mul_eq_div]
  congr 1 <;> field_simp

private theorem near {R L J τ : ℝ} (ht : 0 < τ) (hj : J*τ < 1/2) (x e : Y) :
    ∀ᶠ z in 𝓝 x, ‖z-x‖/L ≤ 1 ∧ drop x R L (z-x) ≤ 1/2 ∧
      0 ≤ τ - radial e L (z-x) ∧ J*(τ - radial e L (z-x)) ≤ (1-drop x R L (z-x))/2 := by
  have hs : ContinuousAt (fun z => ‖z-x‖/L) x := by fun_prop
  have hd : ContinuousAt (fun z => drop x R L (z-x)) x := by unfold drop; fun_prop
  have hr : ContinuousAt (fun z => τ - radial e L (z-x)) x := by fun_prop
  have h1 := hs.eventually_lt continuousAt_const (g := fun _ => 1) (by simp)
  have h2 := hd.eventually_lt continuousAt_const (g := fun _ => 1/2) (by simp [drop])
  have h3 := continuousAt_const.eventually_lt hr (f := fun _ => 0) (by simpa using ht)
  have h4 : ∀ᶠ z in 𝓝 x, J*(τ - radial e L (z-x)) < (1-drop x R L (z-x))/2 :=
    (continuousAt_const.mul hr).eventually_lt ((continuousAt_const.sub hd).div_const 2)
    (by simpa [drop] using hj)
  filter_upwards [h1,h2,h3,h4] with z h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

private theorem scaled {R L M J d C ε : ℝ} {x : Y}
    (hL : 0 < L) (he : L = R * chi R x) (hW : 0 < weight R M x)
    (hc : C ≤ ε*J) (w r : ℝ) :
    weight R M x * L * (d/L - J*(d/L)^2 + w + C*(r/L)^2) ≤
      cost R M J x d + weight R M x * L * w + ε * bend R M J x * r^2 := by
  rw [mul_add,mul_add]
  apply add_le_add
  · apply add_le_add_left
    apply le_trans _ (le_max_right _ _)
    rw [bend,← he]
    apply le_of_eq
    field_simp
  · rw [bend,← he]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (mul_pos hW hL).le)
    apply le_of_eq
    field_simp

end Major
open Major

/-- Uniform affine majorization of the projected penalty near a positive
contact distance. The coefficient of the quadratic error can be made
arbitrarily small relative to the radial concavity. -/
theorem majorant (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ J θ : ℝ, 0 < J ∧ 0 < θ ∧ J * θ < 1/2 ∧
      ∀ R M : ℝ, 0 < R → 0 < M → ∀ x ∈ ball (0 : Space ι) R, ∀ d : ℝ,
        0 < d → d ≤ θ * (R * chi R x) → ∀ e : Space ι, ‖e‖ = 1 →
          ∃ l : Space ι →L[ℝ] ℝ, ∀ᶠ z in 𝓝 x,
            cost R M J z (d - inner ℝ e (z-x)) ≤
              cost R M J x d + l (z-x) + ε * bend R M J x * ‖z-x‖^2 := by
  let b := Fintype.card (Unit ⊕ ι) + 2
  obtain ⟨C,hC,h⟩ := estimate b
  let J := C/ε + 1
  have hJ : 0 < J := by unfold J; positivity
  have hc : C ≤ ε * J := by
    rw [show J = C/ε + 1 from rfl, mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  let θ := min 1 ((1/4)/J)
  have hθ : 0 < θ := by unfold θ; positivity
  have hj : J*θ < 1/2 := by
    have hle : J*θ ≤ 1/4 := (le_div_iff₀' hJ).mp (min_le_right _ _)
    linarith
  refine ⟨J,θ,hJ,hθ,hj,?_⟩
  intro R M hR hM x hx d hd hsmall e he
  have hx' : ‖x‖ < R := by simpa using hx
  have hχ : 0 < chi R x := by
    rw [chi, sub_pos, div_lt_one (sq_pos_of_pos hR)]
    exact pow_lt_pow_left₀ hx' (norm_nonneg _) (by norm_num)
  have hχ' : chi R x ≤ 1 := sub_le_self _ (by positivity)
  let L := R * chi R x
  have hL : 0 < L := mul_pos hR hχ
  have hle : L ≤ R := mul_le_of_le_one_right hR.le hχ'
  have hW : 0 < weight R M x := by unfold weight; positivity
  let τ := d / L
  have ht : 0 < τ := div_pos hd hL
  have ht' : τ ≤ θ := (div_le_iff₀ hL).mpr hsmall
  have ht₁ : τ ≤ 1 := ht'.trans (min_le_left _ _)
  have htJ := (mul_le_mul_of_nonneg_left ht' hJ.le).trans_lt hj
  let l : Space ι →L[ℝ] ℝ := (weight R M x * L) •
    ((-(1-2*J*τ)) • radial e L - (J*τ^2) • slope x R L +
      ((b:ℝ)*(τ-J*τ^2)) • slope x R L)
  refine ⟨l,?_⟩
  filter_upwards [near (R := R) ht htJ x e] with z hz
  obtain ⟨hs,hδ,hη,hb⟩ := hz
  obtain ⟨hq,hq'⟩ := drop_le hL hle x (z-x)
  have hbound := h J τ (radial e L (z-x)) (‖z-x‖/L) (slope x R L (z-x))
    (drop x R L (z-x)) hJ ht.le ht₁ htJ.le (by positivity) hs (radial_le hL he _)
      (slope_le hR hL hx' _) hq hq' hδ hη hb
  rw [price hR hL rfl hW hδ]
  apply (mul_le_mul_of_nonneg_left hbound (mul_pos hW hL).le).trans
  simp only [l,smul_apply,smul_eq_mul,add_apply,
    sub_apply]
  exact scaled hL rfl hW hc _ _

end Hessian.Reg.Perron
