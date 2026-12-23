import Hessian.UnitTest

/-! Classical admissible subsolutions and supersolutions pass the viscosity
tests for the normalized Dirichlet problem. -/
open Filter Metric Set Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

private def vector (b : Point N) : Y :=
  ∑ i, b i • EuclideanSpace.single ((Fintype.equivFin (Unit ⊕ ι)).symm i) 1

private theorem d2_form (f : Y → ℝ) (x : Y) (b : Point N) :
    fderiv ℝ (fderiv ℝ f) x (vector b) (vector b) = dotProduct b ((D2 f x).mulVec b) := by
  simp only [vector, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, D2, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem d2_sub {p q : Y → ℝ} {x : Y}
    (hq : ContDiffAt ℝ 2 q x) (hp : ContDiffAt ℝ 2 p x) :
    D2 (q-p) x = D2 q x - D2 p x := by
  have he : fderiv ℝ (q-p) =ᶠ[𝓝 x] fderiv ℝ q - fderiv ℝ p := by
    filter_upwards [hq.eventually (by norm_num), hp.eventually (by norm_num)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold D2
  rw [he.fderiv_eq, fderiv_sub
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

omit [DecidableEq ι] in
private theorem snd_nonneg {f : Y → ℝ} {x : Y} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) (v : Y) : 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  by_contra! hneg
  obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt (neg_pos.mpr hneg) (2 * ‖v‖^2)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const v).const_add x
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have hc : ∀ᶠ y in 𝓝 x, f x ≤ f y := hm
  have hat := ht.eventually (hc.and (Approx.taylor_bound hf hε))
  have hboth := (hat.and (hn.eventually hat)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t,ht',⟨h₁,h₂⟩,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and hboth).exists
  change 0 < t at ht'
  simp only [add_sub_cancel_left, neg_smul, norm_neg, map_neg, neg_apply, map_smul,
    smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₂ h₃ h₄
  have hmul := mul_lt_mul_of_pos_left he (sq_pos_of_pos ht')
  linarith

/-- At an upper contact the ordinary Hessian of the test function dominates
that of the function under consideration. -/
theorem contact_psd {u φ : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x)
    (hp : ContDiffAt ℝ 2 φ x) (hm : IsLocalMax (u - φ) x) :
    (D2 φ x - D2 u x).PosSemidef := by
  have hmin : IsLocalMin (φ-u) x := by
    have hh : ∀ᶠ y in 𝓝 x, (u - φ) y ≤ (u - φ) x := hm
    exact hh.mono fun y hy => by simp only [Pi.sub_apply] at hy ⊢; linarith
  have hf : ContDiffAt ℝ 2 (φ-u) x := hp.sub hu
  rw [← d2_sub hp hu]
  have hs : (D2 (φ-u) x).IsSymm := by
    ext i j
    exact hf.isSymmSndFDerivAt (by simp) _ _
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro b
  rw [star_trivial, ← d2_form]
  exact snd_nonneg hf hmin _

theorem contact_order (hk : 1 ≤ k) (hkn : k ≤ N)
    {u φ : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x)
    (ha : Chain.Admissible k (D2 u x)) (hp : ContDiffAt ℝ 2 φ x) (hm : IsLocalMax (u - φ) x) :
    Chain.Admissible k (D2 φ x) ∧ op k u x ≤ op k φ x := by
  have hd := contact_psd hu hp hm
  have hc : Chain.Admissible k (D2 φ x - D2 u x) :=
    ⟨Matrix.isHermitian_iff_isSymm.mp hd.isHermitian, fun _ _ _ =>
      Finset.sum_nonneg fun S _ => (hd.submatrix (fun i : S => i.val)).det_nonneg⟩
  have had := ha.add hc (ConeAddition.mixed hkn)
  have hs := ConeAddition.mixed hkn _ _ ha hc k hk le_rfl
  rw [add_sub_cancel] at had hs
  exact ⟨had, (le_add_of_nonneg_right (hc.2 k hk le_rfl)).trans hs⟩

theorem upper_contact (hk : 1 ≤ k) (hkn : k ≤ N)
    {u φ : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x)
    (ha : Chain.Admissible k (D2 u x) ∧ 1 ≤ op k u x)
    (hp : ContDiffAt ℝ 2 φ x) (hm : IsLocalMax (u - φ) x) :
    Chain.Admissible k (D2 φ x) ∧ 1 ≤ op k φ x := by
  obtain ⟨had,hs⟩ := contact_order hk hkn hu ha.1 hp hm
  exact ⟨had,ha.2.trans hs⟩

theorem classical_sub (hk : 1 ≤ k) (hkn : k ≤ N) {u : Y → ℝ} (hu : ContDiff ℝ ∞ u)
    (ha : ∀ x ∈ ball (0 : Y) 1, Chain.Admissible k (D2 u x) ∧ 1 ≤ op k u x) : Sub k u :=
  fun x hx _ => upper_contact hk hkn (hu.contDiffAt.of_le (by simp)) (ha x hx)

theorem lower_contact (hk : 1 ≤ k) (hkn : k ≤ N)
    {u φ : Y → ℝ} {x : Y} (hu : ContDiffAt ℝ 2 u x) (ha : op k u x ≤ 1)
    (hp : ContDiffAt ℝ 2 φ x) (hm : IsLocalMin (u - φ) x)
    (hc : Chain.Admissible k (D2 φ x)) : op k φ x ≤ 1 := by
  have hmax : IsLocalMax (φ-u) x := by
    have hh : ∀ᶠ y in 𝓝 x, (u - φ) x ≤ (u - φ) y := hm
    exact hh.mono fun y hy => by simp only [Pi.sub_apply] at hy ⊢; linarith
  exact (contact_order hk hkn hp hc hu hmax).2.trans ha

theorem classical_super (hk : 1 ≤ k) (hkn : k ≤ N) {u : Y → ℝ} (hu : ContDiff ℝ ∞ u)
    (ha : ∀ x ∈ ball (0 : Y) 1, op k u x ≤ 1) : Super k u :=
  fun x hx _ => lower_contact hk hkn (hu.contDiffAt.of_le (by simp)) (ha x hx)

end Hessian.Reg.Perron
