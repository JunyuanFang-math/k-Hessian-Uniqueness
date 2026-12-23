import Hessian.Model
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology
namespace Hessian.Chain
noncomputable section


/-- Auxiliary function (3.1) and the partial derivatives in (3.2). -/
def G (u v : ℝ) := u + v + u * v / (u + v)
def r (u v : ℝ) := u / (u + v)
def a (u v : ℝ) := 1 + (1 - r u v)^2
def b (u v : ℝ) := 1 + (r u v)^2
def p (u v s t : ℝ) := s - r u v * (s + t)

theorem weights (u v : ℝ) (hu : u < 0) (hv : v < 0) :
    0 < r u v ∧ r u v < 1 ∧ 1 ≤ a u v ∧ a u v ≤ 2 ∧ 1 ≤ b u v ∧ b u v ≤ 2 := by
  have hr : 0 < r u v := div_pos_of_neg_of_neg hu (by linarith)
  have hs : r u v < 1 := (div_lt_iff_of_neg (show u + v < 0 by linarith)).mpr
    (by linarith)
  unfold a b
  exact ⟨hr, hs, by nlinarith [sq_nonneg (1 - r u v)], by nlinarith,
    by nlinarith [sq_nonneg (r u v)], by nlinarith⟩

theorem homogeneous (u v c : ℝ) (hc : c ≠ 0) :
    G (c * u) (c * v) = c * G u v := by
  unfold G
  rw [← mul_add, show c * u * (c * v) = c * (c * (u * v)) by ring,
    mul_div_mul_left _ _ hc, mul_div_assoc, ← mul_add]

variable {U V : ℝ → ℝ} {x s t : ℝ}

theorem G_first (hu : HasDerivAt U s x) (hv : HasDerivAt V t x)
    (hz : U x + V x ≠ 0) :
    HasDerivAt (fun y => G (U y) (V y))
      (a (U x) (V x) * s + b (U x) (V x) * t) x := by
  have h := (hu.add hv).add ((hu.mul hv).div (hu.add hv) hz)
  convert h using 1
  · rfl
  unfold a b r
  simp only [Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

theorem ratio_first (hu : HasDerivAt U s x) (hv : HasDerivAt V t x)
    (hz : U x + V x ≠ 0) :
    HasDerivAt (fun y => r (U y) (V y)) (p (U x) (V x) s t / (U x + V x)) x := by
  convert hu.div (hu.add hv) hz using 1
  · rfl
  unfold p r
  simp only [Pi.add_apply]
  field_simp

/-- Differentiate the first-derivative formula, allowing distinct directions
for the two differentiations. This gives the mixed Hessian entry. -/
theorem G_mixed {S T : ℝ → ℝ} {s' t' : ℝ}
    (hu : HasDerivAt U s x) (hv : HasDerivAt V t x)
    (hS : HasDerivAt S s' x) (hT : HasDerivAt T t' x)
    (hz : U x + V x < 0) :
    HasDerivAt (fun y => a (U y) (V y) * S y + b (U y) (V y) * T y)
      (a (U x) (V x) * s' + b (U x) (V x) * t' +
       2 / |U x + V x| * p (U x) (V x) s t * p (U x) (V x) (S x) (T x)) x := by
  have h := ratio_first hu hv hz.ne
  have ha := (((h.const_sub 1).pow 2).const_add 1).mul hS
  have hb := ((h.pow 2).const_add 1).mul hT
  convert ha.add hb using 1
  · rfl
  unfold a b p
  rw [abs_of_neg hz, div_neg]
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

/-- Formula (3.7) along any line, with (3.2) as the affine special case. -/
theorem G_second (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y)
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y)
    (hU : HasDerivAt (deriv U) s x) (hV : HasDerivAt (deriv V) t x)
    (hz : U x + V x < 0) :
    HasDerivAt (deriv (fun y => G (U y) (V y)))
      (a (U x) (V x) * s + b (U x) (V x) * t +
       2 / |U x + V x| * p (U x) (V x) (deriv U x) (deriv V x) ^ 2) x := by
  have h₁ := hu.self_of_nhds.hasDerivAt
  have h₂ := hv.self_of_nhds.hasDerivAt
  rw [sq, ← mul_assoc]
  apply (G_mixed h₁ h₂ hU hV hz).congr_of_eventuallyEq
  filter_upwards [hu, hv, (h₁.add h₂).continuousAt.eventually_ne hz.ne] with y h₃ h₄ hn
  exact (G_first h₃.hasDerivAt h₄.hasDerivAt hn).deriv


/-- Specialization to the affine line through (u,v) in the direction (s,t). -/
theorem G_affine (u v s t : ℝ) (hz : u + v < 0) :
    let W := fun y : ℝ => G (u + y * s) (v + y * t)
    deriv W 0 = a u v * s + b u v * t ∧
      deriv (deriv W) 0 = 2 / |u+v| * p u v s t ^ 2 := by
  have lin (q z y : ℝ) : HasDerivAt (fun x => q + x * z) z y := by
    simpa only [one_mul] using ((hasDerivAt_id' y).mul_const z).const_add q
  have dl (q z : ℝ) : deriv (fun y => q + y * z) = (fun _ => z) :=
    funext fun y => (lin q z y).deriv
  have dd (q z : ℝ) : HasDerivAt (deriv (fun y => q + y * z)) 0 0 := by
    rw [dl]
    exact hasDerivAt_const _ _
  have h0 : (u + (0 : ℝ) * s) + (v + (0 : ℝ) * t) < 0 := by simpa
  constructor
  · simpa using (G_first (lin u s 0) (lin v t 0) h0.ne).deriv
  · simpa [dl] using (G_second (Eventually.of_forall (fun y => (lin u s y).differentiableAt))
      (Eventually.of_forall (fun y => (lin v t y).differentiableAt))
      (dd u s) (dd v t) h0).deriv

section MatrixChain
variable {n : ℕ} {u v : Point n → ℝ} {z : Point n}

/-- Derivative along an affine line in the domain. -/
theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Point n → F} (hw : DifferentiableAt ℝ w z) (e : Point n) :
    HasDerivAt (fun y : ℝ => w (z + y • e)) (fderiv ℝ w z e) 0 := by
  have h : HasDerivAt (fun y : ℝ => z + y • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have he : HasFDerivAt w (fderiv ℝ w z) ((fun y : ℝ => z + y • e) 0) := by
    simpa using hw.hasFDerivAt
  exact he.comp_hasDerivAt 0 h

theorem first_at (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hz : u z + v z ≠ 0) (e : Point n) :
    fderiv ℝ (fun x => G (u x) (v x)) z e =
      a (u z) (v z) * fderiv ℝ u z e + b (u z) (v z) * fderiv ℝ v z e := by
  have hw : DifferentiableAt ℝ (fun x => G (u x) (v x)) z := by
    simp only [G, div_eq_mul_inv]
    exact (hu.add hv).add ((hu.mul hv).mul ((hu.add hv).inv hz))
  have h := G_first (along hu e) (along hv e) (by simpa)
  simpa using (along hw e).unique h

theorem along_differential (hu : ContDiffAt ℝ 2 u z) (e d : Point n) :
    HasDerivAt (fun y : ℝ => fderiv ℝ u (z + y • e) d)
      (fderiv ℝ (fderiv ℝ u) z e d) 0 := by
  have h := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using (along h e).clm_apply (hasDerivAt_const (0 : ℝ) d)

theorem second_at (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hz : u z + v z < 0) (e d : Point n) :
    fderiv ℝ (fderiv ℝ (fun x => G (u x) (v x))) z e d =
      a (u z) (v z) * fderiv ℝ (fderiv ℝ u) z e d +
      b (u z) (v z) * fderiv ℝ (fderiv ℝ v) z e d +
      2 / |u z + v z| *
      p (u z) (v z) (fderiv ℝ u z e) (fderiv ℝ v z e) *
      p (u z) (v z) (fderiv ℝ u z d) (fderiv ℝ v z d) := by
  have hw : ContDiffAt ℝ 2 (fun x => G (u x) (v x)) z :=
    (hu.add hv).add ((hu.mul hv).div (hu.add hv) hz.ne)
  have h := G_mixed (along (hu.differentiableAt (by norm_num)) e)
    (along (hv.differentiableAt (by norm_num)) e)
    (along_differential hu e d) (along_differential hv e d) (by simpa)
  have hL : Tendsto (fun y : ℝ => z + y • e) (𝓝 0) (𝓝 z) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z).continuousAt.tendsto
  have he := (along_differential hw e d).unique (h.congr_of_eventuallyEq (by
    filter_upwards [hL.eventually (hu.eventually (by norm_num)),
      hL.eventually (hv.eventually (by norm_num)),
      hL.eventually ((hu.add hv).continuousAt.eventually_ne hz.ne)] with y hy hy' hne
    exact first_at (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num)) hne d))
  simpa using he

def vectorP (u v : Point n → ℝ) (z : Point n) : Point n := fun i =>
  p (u z) (v z) (fderiv ℝ u z (Pi.single i 1)) (fderiv ℝ v z (Pi.single i 1))

/-- Equation (3.7) for the full Fréchet Hessian. -/
theorem hessian_G (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hz : u z + v z < 0) :
    hessian (fun x => G (u x) (v x)) z =
      a (u z) (v z) • hessian u z + b (u z) (v z) • hessian v z +
      (2 / |u z + v z|) • Matrix.vecMulVec (vectorP u v z) (vectorP u v z) := by
  ext i j
  simpa [hessian, vectorP, Matrix.vecMulVec_apply, mul_assoc] using
    second_at hu hv hz (Pi.single i 1) (Pi.single j 1)

end MatrixChain


open Matrix
section RankOne
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rows (A : Matrix ι ι ℝ) (w : ι → ℝ) (S : Finset ι) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => A i j + if i ∈ S then c * w i * w j else 0

omit [Fintype ι] in
@[simp] theorem rows_empty (A : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) :
    rows A w ∅ c = A := by
  ext
  simp [rows]

omit [Fintype ι] in
theorem rows_insert (A : Matrix ι ι ℝ) (w : ι → ℝ) (S : Finset ι)
    {i : ι} (hi : i ∉ S) (c : ℝ) :
    rows A w (insert i S) c = (rows A w S c).updateRow i
      ((rows A w S c) i + (c * w i) • w) := by
  ext j k
  by_cases h : j = i
  · subst j
    simp [rows, hi]
  · rw [updateRow_ne h]
    simp [rows, h]

theorem rows_replace (A : Matrix ι ι ℝ) (w : ι → ℝ) (S : Finset ι)
    {i : ι} (hi : i ∉ S) (c : ℝ) :
    ((rows A w S c).updateRow i w).det = (A.updateRow i w).det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    obtain ⟨hne, hi⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    rw [rows_insert _ _ _ hj, updateRow_comm _ (Ne.symm hne)]
    have he := det_updateRow_add_smul_self ((rows A w S c).updateRow i w) (Ne.symm hne) (c * w j)
    rw [updateRow_ne (Ne.symm hne), updateRow_self] at he
    exact he.trans (ih hi)

theorem rows_affine (A : Matrix ι ι ℝ) (w : ι → ℝ) (S : Finset ι) (c : ℝ) :
    (rows A w S c).det = A.det + c * ∑ i ∈ S, w i * (A.updateRow i w).det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [rows_insert _ _ _ hi, det_updateRow_add, updateRow_eq_self,
      det_updateRow_smul, rows_replace _ _ _ hi, ih, Finset.sum_insert hi]
    ring

theorem det_rank_one (A : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) :
    (A + c • vecMulVec w w).det = A.det + c * ∑ i, w i * (A.updateRow i w).det := by
  have he : A + c • vecMulVec w w = rows A w Finset.univ c := by
    ext
    simp [rows, vecMulVec_apply, mul_assoc]
  rw [he, rows_affine]
end RankOne


section Sigma
variable {n : ℕ}

/-- Affinity under rank-one perturbations from the principal minors, including
singular matrices. No matrix inversion or positivity is needed. -/
theorem sigma_affine (j : ℕ) (A : Mat n) (w : Point n) (c : ℝ) :
    sigma j (A + c • vecMulVec w w) =
     sigma j A + c * (sigma j (A + vecMulVec w w) - sigma j A) := by
  unfold sigma
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  let M := A.submatrix (fun i : S => i.val) (fun i : S => i.val)
  let q : S → ℝ := fun i => w i.val
  change (M + c • vecMulVec q q).det = M.det + c * ((M + vecMulVec q q).det - M.det)
  rw [det_rank_one]
  have h := det_rank_one M q 1
  rw [one_smul, one_mul] at h
  rw [h]
  ring

def newton (j : ℕ) (A : Mat n) (w : Point n) :=
  deriv (fun c : ℝ => sigma (j+1) (A + c • vecMulVec w w)) 0

theorem newton_eq (j : ℕ) (A : Mat n) (w : Point n) :
    newton j A w = sigma (j+1) (A + vecMulVec w w) - sigma (j+1) A := by
  unfold newton
  simp_rw [sigma_affine]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    (sigma (j+1) (A + vecMulVec w w) - sigma (j+1) A)).const_add (sigma (j+1) A)).deriv

theorem sigma_rank_one (j : ℕ) (A : Mat n) (w : Point n) (c : ℝ) :
    sigma (j+1) (A + c • vecMulVec w w) =
     sigma (j+1) A + c * newton j A w := by
  rw [newton_eq, sigma_affine]


/-- Symmetry is included here because the viscosity definition uses the
elementary symmetric inequalities only on symmetric matrices. -/
def Admissible (k : ℕ) (A : Mat n) := Aᵀ = A ∧ closedCone k A

/-- The mixed-Hessian positivity input, expressed as superadditivity on the
closed Gårding cone. This is a hypothesis in the higher-order conclusions. -/
def MixedPositivity (n k : ℕ) : Prop :=
  ∀ A B : Mat n, Admissible k A → Admissible k B →
    ∀ l : ℕ, 1 ≤ l → l ≤ k → sigma l A + sigma l B ≤ sigma l (A+B)

variable {A B : Mat n} {k : ℕ}

theorem sigma_smul (j : ℕ) (A : Mat n) (c : ℝ) :
    sigma j (c • A) = c ^ j * sigma j A := by
  unfold sigma
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul,
    Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]

theorem Admissible.smul (hA : Admissible k A) {c : ℝ} (hc : 0 ≤ c) :
    Admissible k (c • A) := by
  refine ⟨by rw [transpose_smul, hA.1], ?_⟩
  intro j hj hjk
  rw [sigma_smul]
  exact mul_nonneg (pow_nonneg hc j) (hA.2 j hj hjk)

theorem Admissible.add (hA : Admissible k A) (hB : Admissible k B)
    (h : MixedPositivity n k) : Admissible k (A + B) := by
  refine ⟨by rw [transpose_add, hA.1, hB.1], ?_⟩
  intro j hj hjk
  exact (add_nonneg (hA.2 j hj hjk) (hB.2 j hj hjk)).trans (h A B hA hB j hj hjk)

theorem rank_admissible (k : ℕ) (w : Point n) : Admissible k (vecMulVec w w) := by
  have hp : (vecMulVec w w).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star w
  refine ⟨transpose_vecMulVec _ _, ?_⟩
  intro j _ _
  exact Finset.sum_nonneg fun S _ => (hp.submatrix (fun i : S => i.val)).det_nonneg

theorem newton_nonneg (h : MixedPositivity n k) (hA : Admissible k A)
    (j : ℕ) (hj : j+1 ≤ k) (w : Point n) :
    0 ≤ newton j A w := by
  rw [newton_eq]
  apply sub_nonneg.mpr
  have hW := rank_admissible k w
  exact (le_add_of_nonneg_right (hW.2 (j+1) (by omega) hj)).trans
    (h _ _ hA hW _ (by omega) hj)

/-- Separate the nonnegative cone remainder from the rank-one perturbation.
This is the algebraic implication in (3.10) at all orders through k. -/
theorem weighted_rank_lower (h : MixedPositivity n k)
    (hA : Admissible k A) (hB : Admissible k B) (w : Point n)
    {α β c : ℝ} (ha : 1 ≤ α) (hb : 1 ≤ β) (hc : 0 ≤ c)
    (j : ℕ) (hj : j+1 ≤ k) :
    sigma (j+1) (A+B) + c * newton j (A+B) w ≤
      sigma (j+1) (α • A + β • B + c • vecMulVec w w) := by
  have h₁ := (hA.add hB h).add ((rank_admissible k w).smul hc) h
  have h₂ := (hA.smul (sub_nonneg.mpr ha)).add (hB.smul (sub_nonneg.mpr hb)) h
  have h₃ := (le_add_of_nonneg_right (h₂.2 (j+1) (by omega) hj)).trans
    (h _ _ h₁ h₂ _ (by omega) hj)
  rw [← sigma_rank_one]
  convert h₃ using 2
  ext i l
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {u v : Point n → ℝ} {z : Point n}

/-- Equation (3.10) for the smooth composite, assuming only superadditivity
of principal-minor sums on pairs of symmetric admissible matrices. -/
theorem top (h : MixedPositivity n k)
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hU : Admissible k (hessian u z)) (hV : Admissible k (hessian v z))
    (hzu : u z < 0) (hzv : v z < 0) (j : ℕ) (hj : j+1 ≤ k) :
    sigma (j+1) (hessian u z + hessian v z) +
      2 * (newton j (hessian u z + hessian v z) (vectorP u v z) / |u z + v z|) ≤
      F (j+1) (fun x => G (u x) (v x)) z := by
  obtain ⟨_, _, ha, _, hb, _⟩ := weights _ _ hzu hzv
  unfold F
  rw [hessian_G hu hv (by linarith), ← mul_div_assoc, mul_div_right_comm]
  exact weighted_rank_lower h hU hV _ ha hb (by positivity) j hj

end Sigma



end
end Hessian.Chain
