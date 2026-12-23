import Hessian.Liouville
import Hessian.MixedCone
import Hessian.ApproxTest

/-! Smooth comparison on a ball for Lemma 4.3. -/
open Filter Metric Set Topology
noncomputable section
namespace Hessian.Liouville.Euclidean

private theorem strictly_increasing {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A B : Mat n} (ha : Chain.Admissible k A) (hd : (B - A).PosDef) :
    sigma k A < sigma k B := by
  have pos (j : ℕ) (hj : j ≤ k) : 0 < sigma j (B - A) := by
    refine Finset.sum_pos (fun S _ => ?_) (Finset.powersetCard_nonempty.mpr ?_)
    · exact (hd.submatrix (e := fun i : S => i.val) Subtype.val_injective).det_pos
    · simpa using hj.trans hkn
  have hc : Chain.Admissible k (B - A) :=
    ⟨Matrix.isHermitian_iff_isSymm.mp hd.isHermitian, fun j _ hj => (pos j hj).le⟩
  have h := ConeAddition.mixed hkn A (B-A) ha hc k hk le_rfl
  rw [add_sub_cancel] at h
  exact (lt_add_of_pos_right _ (pos k le_rfl)).trans_le h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "X" => EuclideanSpace ℝ ι
local notation "N" => Fintype.card ι

private def vector (b : Point N) : X :=
  ∑ i, b i • EuclideanSpace.single ((Fintype.equivFin ι).symm i) 1

private theorem vector_ne {b : Point N} (hb : b ≠ 0) : vector (ι := ι) b ≠ 0 := by
  intro h
  apply hb
  ext i
  have e := congrArg (EuclideanSpace.proj ((Fintype.equivFin ι).symm i) (𝕜 := ℝ)) h
  simp [vector,map_sum,EuclideanSpace.single,PiLp.single_apply] at e
  exact e

private theorem d2_form (f : X → ℝ) (x : X) (b : Point N) :
    fderiv ℝ (fderiv ℝ f) x (vector b) (vector b) = dotProduct b ((D2 f x).mulVec b) := by
  simp only [vector, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, D2, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- At a local minimum of f − ε‖·‖² the second differential of f is
strictly positive in every nonzero direction. -/
private theorem strict_contact {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : Y → ℝ} {x : Y} {ε : ℝ} (he : 0 < ε) (hf : ContDiffAt ℝ 2 f x)
    (hc : ∀ᶠ y in 𝓝 x, f x - ε * ‖x‖^2 ≤ f y - ε * ‖y‖^2)
    {v : Y} (hv : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ f) x v v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const v).const_add x
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have hat := ht.eventually (hc.and (Approx.taylor_bound hf (half_pos he)))
  have hboth := (hat.and (hn.eventually hat)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t,ht',⟨h₁,h₂⟩,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and hboth).exists
  change 0 < t at ht'
  have hpar := congrArg (fun a : ℝ => ε * a) (parallelogram_law_with_norm ℝ x (t • v))
  rw [sub_eq_add_neg x (t • v)] at hpar
  simp only [neg_smul] at h₃ h₄
  simp only [add_sub_cancel_left, norm_neg,
    map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h₂ h₄ hpar
  have hpos := mul_pos (mul_pos he (sq_pos_of_pos ht')) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  apply pos_of_mul_pos_right _ (sq_nonneg t)
  linarith


private theorem d2_sub {p q : X → ℝ} {x : X}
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

/-- Smooth comparison in a ball. A positive interior excess of p over q
would give an interior minimum of q − p − ε‖·‖² for ε small enough. -/
theorem comparison (hk : 1 ≤ k) (hkn : k ≤ N) :
    ∀ R : ℝ, 0 < R → ∀ p q : X → ℝ, smooth k R p → smooth k R q →
      (∀ y ∈ sphere 0 R, p y ≤ q y) → (∀ y ∈ ball 0 R, op k q y ≤ op k p y) →
      ∀ y ∈ ball 0 R, p y ≤ q y := by
  intro R _ p q hp hq hb hF y hy
  by_contra! h
  obtain ⟨ε,he,hs⟩ := exists_pos_mul_lt (sub_pos.mpr h) (R^2)
  let g := fun z : X => q z - p z - ε * ‖z‖^2
  have hgc : ContinuousOn g (closedBall 0 R) :=
    (hq.1.sub hp.1).sub (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  obtain ⟨x,hxc,hmin⟩ := (isCompact_closedBall (0 : X) R).exists_isMinOn
    ⟨y,ball_subset_closedBall hy⟩ hgc
  have hx : x ∈ ball 0 R := by
    rcases (mem_closedBall.mp hxc).lt_or_eq with ht|ht
    · exact mem_ball.mpr ht
    have hx' := hb x (mem_sphere.mpr ht)
    rw [dist_zero_right] at ht
    have hm : g x ≤ g y := hmin (ball_subset_closedBall hy)
    dsimp only [g] at hm
    rw [ht] at hm
    linarith [mul_nonneg he.le (sq_nonneg ‖y‖)]
  have hn := isOpen_ball.mem_nhds hx
  have hc : ∀ᶠ z in 𝓝 x, g x ≤ g z := by
    filter_upwards [hn] with z hz
    exact hmin (ball_subset_closedBall hz)
  have hq' : ContDiffAt ℝ 2 q x := (hq.2.1.contDiffAt hn).of_le (by simp)
  have hp' : ContDiffAt ℝ 2 p x := (hp.2.1.contDiffAt hn).of_le (by simp)
  have hd : (D2 q x - D2 p x).PosDef := by
    have hsym : (D2 q x - D2 p x).IsSymm :=
      Matrix.IsSymm.sub (hq.2.2 x hx).1 (hp.2.2 x hx).1
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
    intro b hb'
    rw [star_trivial, ← d2_sub hq' hp', ← d2_form]
    exact strict_contact he (hq'.sub hp') hc (vector_ne hb')
  exact (strictly_increasing hk hkn (hp.2.2 x hx) hd).not_ge (hF x hx)

end Hessian.Liouville.Euclidean
