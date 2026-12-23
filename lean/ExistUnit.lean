import ExistBall

/-! Translation and dilation reduce classical solvability on every Euclidean
ball to the unit ball. Multiplication by the square of the radius cancels
the two factors from differentiating the change of variables. -/
open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ}

/-- Classical solvability on the Euclidean unit ball for strictly positive
smooth densities and smooth boundary data. -/
def SmoothUnit (n k : ℕ) : Prop :=
  let D := TW2Bridge.coord n '' ball 0 1
  ∀ f g : Point n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ x, 0 < f x) →
    ∃ p : Point n → ℝ, ContDiffOn ℝ 2 p D ∧
      (∀ x ∈ D, closedCone k (hessian p x) ∧ F k p x = f x) ∧
      Tendsto (fun y : D => p y.val - g y.val) (cocompact D) (𝓝 0)

private def normalizeBall (a : Point n) (r : ℝ) (x : Point n) := r⁻¹ • (x - a)

private theorem normalized_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Point n → Y) (a : Point n) (r : ℝ) :
    fderiv ℝ (u ∘ normalizeBall a r) = r⁻¹ • (fderiv ℝ u ∘ normalizeBall a r) := by
  funext x
  unfold Function.comp normalizeBall
  rw [fderiv_comp_sub (f := fun z => u (r⁻¹ • z)) a,fderiv_comp_smul]
  rfl

private theorem normalized_hessian (u : Point n → ℝ) (a : Point n) {r : ℝ}
    (hr : 0 < r) (x : Point n) :
    hessian (r^2 • (u ∘ normalizeBall a r)) x = hessian u (normalizeBall a r x) := by
  have hh : hessian (u ∘ normalizeBall a r) x =
      (r⁻¹)^2 • hessian u (normalizeBall a r x) := by
    unfold hessian
    rw [normalized_derivative, fderiv_const_smul_field (𝕜 := ℝ)
        (f := fderiv ℝ u ∘ normalizeBall a r) r⁻¹,normalized_derivative,
      smul_smul, ← sq]
    rfl
  rw [Homogeneity.d2,hh,smul_smul,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_smul]

private theorem normalize_trace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : X → Y} {B : Y → X} (ha : Continuous A) (hab : Function.LeftInverse A B) :
    Tendsto B (cocompact Y) (cocompact X) := by
  intro s hs
  obtain ⟨K,hK,hks⟩ := mem_cocompact.mp hs
  exact mem_cocompact.mpr ⟨_,hK.image ha,fun y hy =>
    hks (show B y ∈ Kᶜ from fun h => hy ⟨B y,h,hab y⟩)⟩

/-- A classical solution with prescribed density and boundary data. -/
def ClassicalBallData (k : ℕ) (D : Set (Point n)) (f g : Point n → ℝ) : Prop :=
  ∃ p : Point n → ℝ, ContDiffOn ℝ 2 p D ∧
    (∀ x ∈ D, closedCone k (hessian p x) ∧ F k p x = f x) ∧
    Tendsto (fun y : D => p y.val - g y.val) (cocompact D) (𝓝 0)

/-- The boundary values on the unit ball are divided by r². The density
is pulled back by the affine map and needs no extra factor. -/
theorem classical_rescale (k : ℕ) (a : TW2.Space n) {r : ℝ} (hr : 0 < r)
    (f g : Point n → ℝ)
    (h : let U := TW2Bridge.coord n '' ball 0 1
         let A := fun y : Point n => TW2Bridge.coord n a + r • y
         MapsTo A (closure U) (closure (TW2Bridge.coord n '' ball a r)) →
           ClassicalBallData k U (f ∘ A) (fun y => g (A y) / r^2)) :
    ClassicalBallData k (TW2Bridge.coord n '' ball a r) f g := by
  let e := TW2Bridge.coord n
  let U := e '' ball 0 1
  let D := e '' ball a r
  let A := fun y : Point n => e a + r • y
  let B := normalizeBall (e a) r
  have hAB (x : Point n) : A (B x) = x := by
    rw [show A (B x) = e a + r • r⁻¹ • (x - e a) from rfl, smul_inv_smul₀ hr.ne',
      add_sub_cancel]
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul r)
  have hB : ContDiff ℝ 2 B := (contDiff_id.sub contDiff_const).const_smul _
  have hAU : MapsTo A U D := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨a + r • y,?_,by simp [A]⟩
    rw [mem_ball,dist_zero_right] at hy
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left hy hr).trans_eq (mul_one r)
  have hBD : MapsTo B D U := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨r⁻¹ • (x - a),?_,by simp [B,normalizeBall]⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr,mul_one,← dist_eq_norm]
    exact hx
  obtain ⟨u,hu,he,ht⟩ := h (hAU.closure hA.continuous)
  refine ⟨r^2 • (u ∘ B),(hu.comp hB.contDiffOn hBD).const_smul (r^2),?_,?_⟩
  · intro x hx
    have hh := normalized_hessian u (e a) hr x
    rw [hh,F,hh]
    have h' := he (B x) (hBD hx)
    change closedCone k (hessian u (B x)) ∧ F k u (B x) = f (A (B x)) at h'
    rw [hAB] at h'
    exact h'
  · have hco : Tendsto (hBD.restrict B D U) (cocompact D) (cocompact U) :=
      normalize_trace (hA.continuous.restrict hAU) (fun x => Subtype.ext (hAB x.val))
    have hz := (ht.comp hco).const_mul (r^2)
    rw [mul_zero] at hz
    refine hz.congr fun y => ?_
    change r^2 * (u (B y.val) - g (A (B y.val)) / r^2) = r^2 * u (B y.val) - g y.val
    rw [hAB,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]

/-- Scaling gives smooth solvability on every Euclidean ball. -/
theorem smooth_balls_of_unit (h : SmoothUnit n k) : SmoothBalls n k := by
  intro a r hr _ f g hf hg hpos
  apply classical_rescale k a hr f g
  intro U A _
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul r)
  exact h (f ∘ A) (fun y => g (A y) / r^2) (hf.comp hA)
    ((hg.comp hA).div_const _) (fun _ => hpos _)

end Hessian.Verified
