import ExistBarrierGlobal
import ExistObstacle

/-! Approximate the polynomial boundary data while keeping the entire
open unit ball in the free set of the global obstacle problem. -/
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Hessian.Verified.Barrier
open TW2Bridge Quadratic
variable {n k : ℕ}

/-- A smooth upper barrier with strictly negative trace cannot touch the
envelope from above at a positive interior maximum of the difference. -/
theorem upper_bound (hk : 1 ≤ k) {u v : Point n → ℝ} (hu : Continuous u)
    (hv : ContDiff ℝ 2 v) (hv' : ∀ x, 0 < F 1 v x)
    (hs : ∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
      Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x)
    {ε : ℝ} (ht : ∀ x ∈ K n, x ∉ D n → u x + v x ≤ ε) :
    ∀ x ∈ D n, u x + v x ≤ ε := by
  intro x hx
  obtain ⟨y,hy,hm⟩ := (compactK n).exists_isMaxOn ⟨x,inside n hx⟩
    (hu.add hv.continuous).continuousOn
  apply (hm (inside n hx)).trans
  by_cases hi : y ∈ D n
  · have hmax : IsLocalMax (u - -v) y := by
      rw [sub_neg_eq_add]
      exact hm.isLocalMax (mem_of_superset ((isOpenD n).mem_nhds hi) (inside n))
    have h1 := (hs y (-v) hv.neg.contDiffAt hmax).1.2 1 le_rfl hk
    have he : hessian (-v) y = -hessian v y := by
      have hneg : fderiv ℝ (-v) = -fderiv ℝ v := funext fun _ => fderiv_neg
      unfold hessian
      rw [hneg,fderiv_neg]
      rfl
    have h2 := hv' y
    rw [he,Sigma.sigma_one,Matrix.trace_neg] at h1
    rw [F,Sigma.sigma_one] at h2
    linarith
  exact ht y hy hi

theorem obstacle_data (hk : 1 ≤ k) (hkn : k ≤ n) {g : Point n → ℝ} (hg : ContDiff ℝ 2 g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b v O : Point n → ℝ) (C : ℝ),
      Continuous O ∧ (∀ x h, O (x+h) + O (x-h) - 2*O x ≤ C*‖h‖^2) ∧
      ContDiff ℝ 2 b ∧ b ≤ O ∧ (∀ x, Chain.Admissible k (hessian b x) ∧ 1 ≤ F k b x) ∧
      ContDiff ℝ 2 v ∧ (∀ x, 0 < F 1 v x) ∧
      (∀ x ∈ K n, x ∉ D n → b x = g x ∧ O x = g x + ε ∧ v x = -g x) ∧
      ∀ x ∈ D n, ε < O x + v x := by
  obtain ⟨φ,hφ,hc,hφ1⟩ := cutoff n
  let G := φ * g
  have hG : ContDiff ℝ 2 G := hφ.mul hg
  have hGc : HasCompactSupport G := hc.mul_right
  obtain ⟨t,ht,hb⟩ := global_shift hk hkn hG hGc
  obtain ⟨s,hs,hv⟩ := global_shift le_rfl (hk.trans hkn) hG.neg hGc.neg
  let b := G + q t (-t)
  let v := -G + q s (-s)
  let d := fun x : Point n => φ x * (ε+(t+s)*(1-normSq x))
  let a := fun x => d x * d x / ε
  let O := b + a
  have hd : ContDiff ℝ 2 d :=
    hφ.mul (contDiff_const.add (contDiff_const.mul (contDiff_const.sub smooth_sq)))
  have hdc : HasCompactSupport d :=
    hc.mul_right (f' := fun x => ε+(t+s)*(1-normSq x))
  have ha : ContDiff ℝ 2 a := (hd.mul hd).div_const _
  have hac : HasCompactSupport a := by
    simp only [a,div_eq_mul_inv]
    exact (hdc.mul_right (f' := d)).mul_right (f' := fun _ => ε⁻¹)
  obtain ⟨L,hL⟩ := compact_semi (hG.add ha) (hGc.add hac)
  obtain ⟨J,hJ⟩ := quad_semi (n := n) ht (-t)
  have hbc : ContDiff ℝ 2 b := hG.add (smooth _ _)
  refine ⟨b,v,O,L+J,hbc.continuous.add ha.continuous,?_,hbc,?_,
    fun x => ⟨(hb x).1,(hb x).2.le⟩,hG.neg.add (smooth _ _),
    fun x => zero_lt_one.trans (hv x).2,?_,?_⟩
  · intro x h
    have hl := hL x h
    have hj := hJ x h
    simp only [O,b,Pi.add_apply] at hl ⊢
    linarith only [hl,hj]
  · intro x
    exact le_add_of_nonneg_right (div_nonneg (mul_self_nonneg (d x)) hε.le)
  · intro x hx hn
    simp only [O,b,v,a,d,G,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,hφ1 x hx,q,sphere_eq hx hn]
    field_simp
    ring_nf
    simp
  · intro x hx
    have hpos : 0 < (t+s)*(1-normSq x) := mul_pos (add_pos ht hs) (sub_pos.mpr (sq_lt hx))
    have hsq : 0 < (t+s)*(1-normSq x) + ((t+s)*(1-normSq x))^2/ε := by positivity
    have he : O x + v x = ε + ((t+s)*(1-normSq x) + ((t+s)*(1-normSq x))^2/ε) := by
      simp only [O,b,v,a,d,Pi.add_apply,Pi.neg_apply,hφ1 x (inside n hx),q]
      field_simp
      ring
    rw [he]
    exact lt_add_of_pos_right _ hsq

/-- For every positive trace error we have a semiconcave solution of the
viscosity equation on the full open ball. The semiconcavity constant may
depend on that error. -/
theorem approximate (hk : 1 ≤ k) (hkn : k ≤ n) {g : Point n → ℝ} (hg : ContDiff ℝ 2 g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : Point n → ℝ) (C : ℝ), Continuous u ∧
      (∀ x h, u (x+h) + u (x-h) - 2*u x ≤ C*‖h‖^2) ∧
      (∀ x φ, ContDiffAt ℝ 2 φ x → IsLocalMax (u-φ) x →
        Chain.Admissible k (hessian φ x) ∧ 1 ≤ F k φ x) ∧
      (∀ x ∈ D n, ∀ φ, ContDiffAt ℝ 2 φ x → IsLocalMin (u-φ) x →
        Chain.Admissible k (hessian φ x) → F k φ x ≤ 1) ∧
      ∀ x ∈ K n, x ∉ D n → g x ≤ u x ∧ u x ≤ g x + ε := by
  obtain ⟨b,v,O,C,hO,hsemi,hb,hle,hbk,hv,hv',htr,hgap⟩ := obstacle_data hk hkn hg hε
  obtain ⟨u,hu,hbu,huO,hs,hsub,hsuper⟩ := obstacle_solution hk hkn O b C hO hsemi hb hle hbk
  have hbound : ∀ x ∈ K n, x ∉ D n → u x + v x ≤ ε := by
    intro x hx hn
    obtain ⟨_,hox,hvx⟩ := htr x hx hn
    rw [hvx]
    exact (add_le_add_left ((huO x).trans_eq hox) _).trans_eq (by ring)
  refine ⟨u,C,hu,hs,hsub,fun x hx => hsuper x ?_,?_⟩
  · exact lt_of_add_lt_add_right ((upper_bound hk hu hv hv' hsub hbound x hx).trans_lt (hgap x hx))
  · intro x hx hn
    obtain ⟨hbx,hox,_⟩ := htr x hx hn
    exact ⟨hbx.symm.le.trans (hbu x),(huO x).trans_eq hox⟩

end Hessian.Verified.Barrier
