import Hessian.StableSigma
import Hessian.NewtonQuadratic

/-! Positive polarization on the full cone. Differentiate in one admissible
direction at a time. Stability in the complex tube is preserved because the
logarithmic derivative on each complex line has negative imaginary part.
Finally shift all arguments by εI to reach the closed cone. -/
open Matrix Filter Topology Hessian.MatrixPart
noncomputable section
namespace Hessian.Stable
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k d : ℕ}
local notation "M" => Matrix ι ι ℝ

theorem cone_add {A B : M} (ha : cone k A) (hb : cone k B) {t : ℝ} (ht : 0 ≤ t) :
    cone k (A + t • B) := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa using ha
  let e := (Fintype.equivFin ι).symm
  have sub {D : M} (hd : cone k D) : cone k (D.submatrix e e) :=
    ⟨by rw [transpose_submatrix,hd.1], fun l hl => by
      rw [Sigma.sigma_transport]
      exact hd.2 l hl⟩
  have hc : cone k ((t • B).submatrix e e) := by
    refine ⟨by rw [transpose_submatrix,transpose_smul,hb.1],fun l hl => ?_⟩
    change 0 < MatrixPart.sigma (t • B.submatrix e e) l
    rw [← Sigma.sigma_eq, Chain.sigma_smul, Sigma.sigma_eq]
    exact mul_pos (pow_pos ht _) ((sub hb).2 l hl)
  refine ⟨by rw [transpose_add,transpose_smul,ha.1,hb.1],?_⟩
  rintro (_|l) hl
  · rw [Sigma.sigma_zero]; exact zero_lt_one
  rw [← Sigma.sigma_transport _ e]
  exact (add_pos ((sub ha).2 _ hl) (hc.2 _ hl)).trans_le
    (ConeAddition.open_add ⟨(sub ha).1,fun i hi => (sub ha).2 i (hi.trans hl)⟩
      ⟨hc.1,fun i hi => hc.2 i (hi.trans hl)⟩)

variable {S : Type} [Fintype S] {c : S → ℝ} {L : S → Matrix ι ι ℝ →ₗ[ℝ] ℝ}

structure StableOn (L : S → M →ₗ[ℝ] ℝ) (c : S → ℝ) (k d : ℕ) : Prop where
  positive : ∀ {X : M}, cone k X → 0 < ∑ s, c s * L s X ^ d
  nonzero : ∀ {X Y : M}, Xᵀ = X → cone k Y →
    (∑ s, (c s : ℂ) * ((L s X : ℂ) + Complex.I * L s Y)^d) ≠ 0

theorem StableOn.restrict_line (h : StableOn L c k d)
    {A B D : M} (ha : Aᵀ = A) (hb : cone k B) (hd : cone k D)
    (z : ℂ) (hz : 0 ≤ z.im) :
    (∑ s, (c s : ℂ) * ((L s A : ℂ) + Complex.I * L s B + z * L s D)^d) ≠ 0 := by
  have hs : (A + z.re • D)ᵀ = A + z.re • D := by
    rw [transpose_add,transpose_smul,ha,hd.1]
  apply ne_of_eq_of_ne _ (h.nonzero hs (cone_add hb hd hz))
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_add,map_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  conv_lhs => rw [← Complex.re_add_im z]
  ring

theorem StableOn.lower (h : StableOn L c k (d+1)) {D : M} (hd : cone k D) :
    StableOn L (fun s => c s * L s D) k d := by
  refine ⟨fun {Y} hy => ?_, fun {X Y} hx hy => ?_⟩
  · apply next_pos c (fun s => L s D) d (fun s => L s Y) (h.positive hy) (h.positive hd)
    intro z hz
    simpa using h.restrict_line (A := 0) (by simp) hy hd z hz
  · have hr := derivative_im c (fun s => (L s X : ℂ) + Complex.I * L s Y)
      (fun s => L s D) d (h.positive hd) (h.restrict_line hx hy hd)
    intro he
    rw [he,mul_zero,zero_div,Complex.zero_im] at hr
    exact lt_irrefl _ hr

theorem StableOn.product (h : StableOn L c k d) (A : Fin d → M)
    (ha : ∀ b, cone k (A b)) {B : M} (hb : cone k B) :
    0 < ∑ s, c s * ∏ b, L s (A b) := by
  induction d generalizing c with
  | zero => simpa using h.positive hb
  | succ d ih =>
    have hr := ih (h.lower (ha 0)) (fun b => A b.succ) (fun b => ha b.succ)
    simpa only [Fin.prod_univ_succ,mul_assoc] using hr


theorem nonnegative (hd : d+1 ≤ Fintype.card ι)
    (rep : ∀ X : M, MatrixPart.sigma X (d+1) = ∑ s, c s * (L s X)^(d+1))
    (A : Fin d → M) (ha : ∀ b, A b ∈ closure {X | cone (d+1) X})
    {B : M} (hb : B ∈ closure {X | cone (d+1) X}) :
    0 ≤ ∑ s, c s * L s B * ∏ b, L s (A b) := by
  have hs : StableOn L c (d+1) (d+1) :=
    ⟨fun {X} hx => by rw [← rep]; exact hx.2 _ le_rfl,
      fun {_ _} hx hy => tube (c := c) (L := L) hd rep hx hy⟩
  let f := fun t : ℝ => ∑ s, c s * L s (B + t • 1) * ∏ b, L s (A b + t • 1)
  have hc : Continuous f := by
    have hl : ∀ s, Continuous (L s) := fun s => (L s).continuous_of_finiteDimensional
    unfold f
    fun_prop
  have he : 0 ≤ f 0 := by
    apply ge_of_tendsto (hc.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have shift {X : M} (hx : X ∈ closure {Y | cone (d+1) Y}) : cone (d+1) (X + t • 1) := by
      have hx' := (Sigma.closure_iff hd).mp hx
      exact Sigma.shift_strict ht hd hx'.1 hx'.2
    exact ((hs.lower (shift hb)).product (fun b => A b + t • 1)
      (fun b => shift (ha b)) (shift hb)).le
  simpa [f] using he

end Hessian.Stable

namespace Hessian.Newton
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Part (iii) of Proposition 2.4. Every argument may be different, including at the
boundary of the cone. -/
theorem full_positive (hj : j < Fintype.card ι) (A : Fin j → Matrix ι ι ℝ)
    (ha : ∀ b, A b ∈ closure {X | cone (j+1) X}) :
    (full A).PosSemidef := by
  obtain ⟨S,inst,c,L,rep⟩ := sigma_powers (ι := ι) (j+1)
  apply full_pos (c := c) (L := L) rep A (fun b => closure_symmetric (ha b))
  intro q
  apply Stable.nonnegative (c := c) (L := L) hj rep A ha
  have hq : (vecMulVec q q).PosSemidef := by simpa using posSemidef_vecMulVec_self_star q
  apply Sigma.in_closure hj (transpose_vecMulVec q q)
  intro l _ _
  simp only [MatrixPart.sigma, pencil, coeff_det_one_add_X_smul_eq_sum_minors]
  exact Finset.sum_nonneg fun s _ => (hq.submatrix (fun i : s => i.val)).det_nonneg

end Hessian.Newton
