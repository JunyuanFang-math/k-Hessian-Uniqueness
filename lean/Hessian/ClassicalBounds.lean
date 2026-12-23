import Hessian.Step
import Hessian.MixedCone

/-! Derivation of the uniform bounds in Section 3 from the single-function
Trudinger–Wang estimates and the classical mixed Hessian identities.
Use the Euclidean metric throughout, in the same coordinates as Step.Data. -/
open MeasureTheory Metric Filter Topology Matrix Set
open Hessian.MatrixPart Hessian.Error Hessian.Divergence Hessian.Descent
namespace Hessian.ClassicalBounds
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "J" => Unit ⊕ ι
local notation "Y" => EuclideanSpace ℝ (Unit ⊕ ι)
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "M" => Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ

/- The same chain rule as Chain.second_at, allowing a Euclidean domain. -/
section MatrixChain
open Chain
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X → ℝ} {z : X}

set_option maxHeartbeats 900000 in
/-- Derivative along an affine line in the domain. -/
theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : X → F} (hw : DifferentiableAt ℝ w z) (e : X) :
    HasDerivAt (fun y : ℝ => w (z + y • e)) (fderiv ℝ w z e) 0 := by
  have h : HasDerivAt (fun y : ℝ => z + y • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have he : HasFDerivAt w (fderiv ℝ w z) ((fun y : ℝ => z + y • e) 0) := by
    simpa using hw.hasFDerivAt
  exact he.comp_hasDerivAt 0 h

theorem first_at (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hz : u z + v z ≠ 0) (e : X) :
    fderiv ℝ (fun x => G (u x) (v x)) z e =
      a (u z) (v z) * fderiv ℝ u z e + b (u z) (v z) * fderiv ℝ v z e := by
  have hw : DifferentiableAt ℝ (fun x => G (u x) (v x)) z := by
    simp only [G, div_eq_mul_inv]
    exact (hu.add hv).add ((hu.mul hv).mul ((hu.add hv).inv hz))
  have h := G_first (along hu e) (along hv e) (by simpa)
  simpa using (along hw e).unique h

theorem along_differential (hu : ContDiffAt ℝ 2 u z) (e d : X) :
    HasDerivAt (fun y : ℝ => fderiv ℝ u (z + y • e) d)
      (fderiv ℝ (fderiv ℝ u) z e d) 0 := by
  have h := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using (along h e).clm_apply (hasDerivAt_const (0 : ℝ) d)

theorem second_at (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hz : u z + v z < 0) (e d : X) :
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


end MatrixChain

def axis (i : J) : Y := EuclideanSpace.single i 1
def grad (f : Y → ℝ) (x : Y) (i : J) := fderiv ℝ f x (axis i)
def H (f : Y → ℝ) (x : Y) : M := Matrix.of fun i j =>
  fderiv ℝ (fderiv ℝ f) x (axis i) (axis j)

omit [DecidableEq ι] in
def idx (ι : Type*) [Fintype ι] := (Fintype.equivFin (Unit ⊕ ι)).symm

def pull (A : M) := A.submatrix (idx ι) (idx ι)

def Adm (k : ℕ) (A : M) := Chain.Admissible k (pull A)

theorem sig_pull (A : M) (j : ℕ) : Hessian.sigma j (pull A) = MatrixPart.sigma A j := by
  rw [Sigma.sigma_eq, pull, Sigma.sigma_transport]

theorem adm_closure {k : ℕ} (hk : k ≤ N) {A : M} (h : Adm k A) :
    A ∈ closure {B | cone k B} := by
  apply Sigma.in_closure hk
  · have hs := h.1
    ext i j
    obtain ⟨a,rfl⟩ := (idx ι).surjective i
    obtain ⟨b,rfl⟩ := (idx ι).surjective j
    exact congrArg (fun T => T a b) hs
  · intro j hj hl
    rw [← sig_pull]
    exact h.2 j hj hl

variable {k : ℕ}

omit [DecidableEq ι] in
theorem adm_add (mix : Chain.MixedPositivity N k) {A B : M} (ha : Adm k A) (hb : Adm k B) :
    Adm k (A+B) := by
  exact Chain.Admissible.add ha hb mix

omit [DecidableEq ι] in
theorem adm_composite (mix : Chain.MixedPositivity N k) {A B : M}
    (ha : Adm k A) (hb : Adm k B) (p : J → ℝ)
    {α β c : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hc : 0 ≤ c) :
    Adm k (α • A + β • B + c • vecMulVec p p) :=
  ((Chain.Admissible.smul ha (zero_le_one.trans hα)).add
    (Chain.Admissible.smul hb (zero_le_one.trans hβ)) mix).add
    ((Chain.rank_admissible k (p ∘ idx ι)).smul hc) mix

theorem rank_lower (mix : Chain.MixedPositivity N k) {A B : M}
    (ha : Adm k A) (hb : Adm k B) (p : J → ℝ)
    {α β c : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hc : 0 ≤ c)
    (j : ℕ) (hj : j+1 ≤ k) :
    MatrixPart.sigma (A+B) (j+1) + c * newtonForm (A+B) p j ≤
      MatrixPart.sigma (α • A + β • B + c • vecMulVec p p) (j+1) := by
  rw [← sig_pull, ← sig_pull (α • A + β • B + c • vecMulVec p p),
    ← Sigma.form_transport (A+B) (idx ι) p j, ← Sigma.newton_eq]
  exact Chain.weighted_rank_lower mix ha hb (p ∘ idx ι) hα hβ hc j hj

theorem coordinate (L : Y →L[ℝ] ℝ) (i : J) :
    ((InnerProductSpace.toDual ℝ Y).symm L).ofLp i = L (axis i) := by
  rw [← InnerProductSpace.toDual_symm_apply]
  rw [axis, EuclideanSpace.inner_single_right]
  simp

theorem numerator_coord {u v : Y → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (x : Y) (i : J) :
    Step.Data.numerator u v x i = Chain.p (u x) (v x) (grad u x i) (grad v x i) := by
  rw [Step.Data.numerator, coordinate, fderiv_add (hu x) (hv x)]
  rfl

theorem hess_sum {u v : Y → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Y) :
    H (u+v) x = H u x + H v x := by
  have he : fderiv ℝ (u+v) = fderiv ℝ u + fderiv ℝ v :=
    funext fun y => fderiv_add (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hdv := (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  ext i j
  rw [H, he, fderiv_add hdu hdv]
  rfl

def W (u v : Y → ℝ) (x : Y) := Chain.G (u x) (v x)

theorem hess_W {u v : Y → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : Y) (hz : u x + v x < 0) :
    H (W u v) x = Chain.a (u x) (v x) • H u x + Chain.b (u x) (v x) • H v x +
      (2 / |u x + v x|) • vecMulVec (Step.Data.numerator u v x) (Step.Data.numerator u v x) := by
  ext i j
  have ht := second_at (hu.contDiffAt (x := x)) hv.contDiffAt hz (axis i) (axis j)
  unfold W
  simp only [H, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, numerator_coord (hu.differentiable (by norm_num))
      (hv.differentiable (by norm_num)), grad, ht]
  ring

def good (k : ℕ) (u : Y → ℝ) := ContDiff ℝ 3 u ∧ (∀ x, u x < 0) ∧ (∀ x, Adm k (H u x))

def F (l : ℕ) (f : Y → ℝ) (x : Y) := MatrixPart.sigma (H f x) l
def G2 (l : ℕ) (f : Y → ℝ) (x : Y) := (grad f x ⬝ᵥ grad f x) * F l f x
def av (f : Y → ℝ) (r : ℝ) := ⨍ x in closedBall 0 r, |f x|

variable {u v : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ}
theorem good.two (hu : good k u) : ContDiff ℝ 2 u := hu.1.of_le (by norm_num)
theorem good.diff (hu : good k u) : Differentiable ℝ u := hu.1.differentiable (by norm_num)
theorem good.sum (hu : good k u) (hv : good k v) (mix : Chain.MixedPositivity N k) :
    good k (u+v) := by
  refine ⟨hu.1.add hv.1, fun x => add_neg (hu.2.1 x) (hv.2.1 x), fun x => ?_⟩
  rw [hess_sum hu.two hv.two]
  exact adm_add mix (hu.2.2 _) (hv.2.2 _)

theorem good.comp (hu : good k u) (hv : good k v) (mix : Chain.MixedPositivity N k) :
    good k (W u v) := by
  have hz (x : Y) := add_neg (hu.2.1 x) (hv.2.1 x)
  refine ⟨(hu.1.add hv.1).add ((hu.1.mul hv.1).div (hu.1.add hv.1) (fun x => (hz x).ne)), ?_, ?_⟩
  · intro x
    exact add_neg (hz _) (div_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (hu.2.1 _) (hv.2.1 _)) (hz _))
  · intro x
    rw [hess_W hu.two hv.two x (hz x)]
    obtain ⟨_,_,ha,_,hb,_⟩ := Chain.weights _ _ (hu.2.1 x) (hv.2.1 x)
    exact adm_composite mix (hu.2.2 _) (hv.2.2 _) _ ha hb (by positivity)

theorem good.cH (hu : good k u) : Continuous (H u) := by
  apply continuous_matrix
  intro i j
  exact ((((hu.two.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const)

theorem good.cF (hu : good k u) (l : ℕ) : Continuous (F l u) :=
  (MatrixPart.continuous_sigma _).comp hu.cH

theorem good.cgrad (hu : good k u) : Continuous (grad u) := by
  apply continuous_pi
  intro i
  exact (hu.1.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem good.cG (hu : good k u) (l : ℕ) : Continuous (G2 l u) :=
  (hu.cgrad.dotProduct hu.cgrad).mul (hu.cF l)

theorem good.sign {l : ℕ} (hu : good k u) (hl : l ≤ k) (x : Y) : 0 ≤ F l u x := by
  by_cases he : l = 0
  · rw [he, F, Sigma.sigma_zero]
    exact zero_le_one
  rw [F, ← sig_pull]
  exact (hu.2.2 x).2 l (by omega) hl

/-- Single-function estimates. Only nonpositive, smooth, admissible
functions on the ambient space are needed. -/
structure Estimates (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop where
  dimension : k ≤ Fintype.card (Unit ⊕ ι)
  mass : ∀ l, 1 ≤ l → l ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ), good k f → ∀ R > 0,
    (∫ x in closedBall 0 R, F l f x) ≤ C * R ^ (Fintype.card (Unit ⊕ ι) - 2*l) * av f (2*R) ^ l
  weighted : ∀ l, l+2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ), good k f → ∀ R > 0,
    (∫ x in closedBall 0 R, G2 l f x) ≤ C * R ^ (Fintype.card (Unit ⊕ ι) - 2*l - 2) * av f (2*R) ^ (l+2)
  mean : ∀ (f : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ), good k f → ∀ r R, 0 < r → r ≤ R → av f R ≤ av f r

theorem Estimates.mixed (h : Estimates ι k) : Chain.MixedPositivity N k :=
  ConeAddition.mixed h.dimension

/-- The two smooth approximation sequences and their volume limits. -/
structure Pair (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  u : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → ℝ
  v : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → ℝ
  U : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ
  V : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ
  hu : ∀ m, good k (u m)
  hv : ∀ m, good k (v m)
  anti : Antitone (fun m x => u m x + v m x)
  lim : ∀ᵐ x ∂volume, U x < 0 ∧ V x < 0 ∧
    Tendsto (fun m => u m x) atTop (𝓝 (U x)) ∧ Tendsto (fun m => v m x) atTop (𝓝 (V x))
  localInt : ∀ R > 0, IntegrableOn (U+V) (closedBall 0 R) volume

omit [DecidableEq ι] in
theorem av_nonneg (u : Y → ℝ) (r : ℝ) : 0 ≤ av u r :=
  average_nonneg (fun _ => abs_nonneg _)

omit [DecidableEq ι] in
theorem av_le {f g : Y → ℝ} {r : ℝ}
    (hf : IntegrableOn f (closedBall 0 r) volume) (hg : IntegrableOn g (closedBall 0 r) volume)
    (h : ∀ᵐ x ∂volume, |f x| ≤ 2 * |g x|) :
    av f r ≤ 2 * av g r := by
  unfold av
  rw [← average_const_mul, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf.abs (hg.abs.const_mul 2)
    (ae_restrict_of_ae h)) (by positivity)

namespace Pair
variable (P : Pair ι k)

def z (m : ℕ) := P.u m + P.v m
def w (m : ℕ) := W (P.u m) (P.v m)
def s (m : ℕ) := P.u m + P.z m

theorem gz (h : Estimates ι k) (m : ℕ) : good k (P.z m) := (P.hu m).sum (P.hv m) h.mixed
theorem gw (h : Estimates ι k) (m : ℕ) : good k (P.w m) := (P.hu m).comp (P.hv m) h.mixed
theorem gs (h : Estimates ι k) (m : ℕ) : good k (P.s m) := (P.hu m).sum (P.gz h m) h.mixed

def T (h : Estimates ι k) : Step.Data ι where
  A m := H (P.z m)
  p m := Step.Data.numerator (P.u m) (P.v m)
  Z := P.z
  ca m := (P.gz h m).cH
  cp m := by
    apply continuous_pi
    intro i
    simp_rw [numerator_coord (P.hu m).diff (P.hv m).diff]
    have hu := (P.hu m).1.continuous
    have hv := (P.hv m).1.continuous
    have hdu := continuous_apply i |>.comp (P.hu m).cgrad
    have hdv := continuous_apply i |>.comp (P.hv m).cgrad
    exact hdu.sub ((hu.div (hu.add hv) (fun x => ((P.gz h m).2.1 x).ne)).mul (hdu.add hdv))
  cz m := (P.gz h m).1.continuous
  hz m := (P.gz h m).2.1
  anti := P.anti

theorem bound (m : ℕ) (x : Y) : |P.w m x| ≤ 2 * |P.z m x| ∧ |P.s m x| ≤ 2 * |P.z m x| := by
  have hu := (P.hu m).2.1 x
  have hv := (P.hv m).2.1 x
  have hz := add_neg hu hv
  have hr : P.u m x * P.v m x / (P.u m x + P.v m x) ≤ 0 :=
    (div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hu hv) hz).le
  have hq : P.u m x + P.v m x ≤ P.u m x * P.v m x / (P.u m x + P.v m x) := by
    apply (le_div_iff_of_neg hz).mpr
    nlinarith [sq_nonneg (P.u m x), sq_nonneg (P.v m x), mul_pos_of_neg_of_neg hu hv]
  simp only [w, W, Chain.G, s, z, Pi.add_apply, abs_of_neg hz,
    abs_of_neg (add_neg_of_neg_of_nonpos hz hr), abs_of_neg (add_neg hu hz)]
  constructor <;> linarith

theorem z_le (m : ℕ) : ∀ᵐ x ∂volume, |P.z m x| ≤ |(P.U + P.V) x| := by
  filter_upwards [P.lim] with x hx
  have hsum := hx.2.2.1.add hx.2.2.2
  have hm : P.U x + P.V x ≤ P.z m x :=
    le_of_tendsto hsum ((eventually_ge_atTop m).mono fun i hi => P.anti hi x)
  rw [Pi.add_apply, abs_of_neg (add_neg hx.1 hx.2.1), z, Pi.add_apply, abs_of_neg (add_neg ((P.hu m).2.1 x) ((P.hv m).2.1 x))]
  exact neg_le_neg hm

theorem av_z (h : Estimates ι k) (m : ℕ) {R : ℝ} (hr : 0 < R) :
    av (P.z m) R ≤ av (P.U + P.V) R := by
  unfold av
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hi := (P.gz h m).1.continuous.abs.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 R)
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hi (P.localInt R hr).abs
    (ae_restrict_of_ae (P.z_le m))) (by positivity)

theorem av_w (h : Estimates ι k) (m : ℕ) (R : ℝ) :
    av (P.w m) R ≤ 2 * av (P.z m) R :=
  av_le ((P.gw h m).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    ((P.gz h m).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun x => (P.bound m x).1)

theorem av_s (h : Estimates ι k) (m : ℕ) (R : ℝ) :
    av (P.s m) R ≤ 2 * av (P.z m) R :=
  av_le ((P.gs h m).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    ((P.gz h m).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun x => (P.bound m x).2)

theorem top (h : Estimates ι k) (m j : ℕ) (hj : j+1 ≤ k) (x : Y) :
    2*(P.T h).E j m x ≤ F (j+1) (P.w m) x := by
  have hu := P.hu m
  have hv := P.hv m
  have hs := (P.gz h m).sign hj x
  apply (le_add_of_nonneg_left hs).trans
  obtain ⟨_,_,ha,_,hb,_⟩ := Chain.weights _ _ (hu.2.1 x) (hv.2.1 x)
  change MatrixPart.sigma (H (P.u m + P.v m) x) (j+1) +
    2 * (newtonForm (H (P.u m + P.v m) x) (Step.Data.numerator (P.u m) (P.v m) x) j /
          |P.u m x + P.v m x|) ≤ MatrixPart.sigma (H (W (P.u m) (P.v m)) x) (j+1)
  rw [hess_sum hu.two hv.two, hess_W hu.two hv.two x (add_neg (hu.2.1 x) (hv.2.1 x)),
    ← mul_div_assoc, mul_div_right_comm]
  exact rank_lower h.mixed (hu.2.2 x) (hv.2.2 x) _ ha hb (by positivity) j hj

theorem mixed_mono (h : Estimates ι k) (m l : ℕ) (hl : l ≤ k) (x : Y) :
    F l (P.z m) x ≤ F l (P.s m) x := by
  have hu := P.hu m
  have hz := P.gz h m
  by_cases he : l = 0
  · simp only [F, he, Sigma.sigma_zero, le_refl]
  rw [s, F, F, hess_sum hu.two hz.two, ← sig_pull, ← sig_pull]
  apply (le_add_of_nonneg_left ((hu.2.2 x).2 l (by omega) hl)).trans
  exact h.mixed _ _ (hu.2.2 x) (hz.2.2 x) l (by omega) hl

theorem p_bound (h : Estimates ι k) (m : ℕ) (x : Y) :
    ((P.T h).p m x ⬝ᵥ (P.T h).p m x) ≤
    2 * (grad (P.s m) x ⬝ᵥ grad (P.s m) x) +
    8 * (grad (P.z m) x ⬝ᵥ grad (P.z m) x) := by
  have hu := P.hu m
  have hv := P.hv m
  have hz := P.gz h m
  obtain ⟨hr0, hr1, _⟩ := Chain.weights _ _ (hu.2.1 x) (hv.2.1 x)
  let r := Chain.r (P.u m x) (P.v m x)
  have hr : (1+r)^2 ≤ 4 := by dsimp [r]; nlinarith
  have hse (i : J) : grad (P.s m) x i = grad (P.u m) x i + grad (P.z m) x i := by
    rw [grad, s, fderiv_add (hu.diff x) (hz.diff x)]
    rfl
  have hze (i : J) : grad (P.z m) x i = grad (P.u m) x i + grad (P.v m) x i := by
    rw [grad, z, fderiv_add (hu.diff x) (hv.diff x)]
    rfl
  have hp (i : J) : (P.T h).p m x i = grad (P.s m) x i - (1+r) * grad (P.z m) x i := by
    change Step.Data.numerator (P.u m) (P.v m) x i = _
    rw [numerator_coord hu.diff hv.diff, Chain.p, hse, hze]
    dsimp only [r]
    ring
  rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hp]
  have hsq := mul_le_mul_of_nonneg_right hr (sq_nonneg (grad (P.z m) x i))
  nlinarith only [hsq, sq_nonneg (grad (P.s m) x i + (1+r) * grad (P.z m) x i)]

def mixF (h : Estimates ι k) (l m : ℕ) (x : Y) :=
  ((P.T h).p m x ⬝ᵥ (P.T h).p m x) * F l (P.z m) x

theorem mixed_pointwise (h : Estimates ι k) (m l : ℕ) (hl : l ≤ k) (x : Y) :
    P.mixF h l m x ≤ 2 * G2 l (P.s m) x + 8 * G2 l (P.z m) x := by
  have hdz : 0 ≤ (grad (P.s m) x ⬝ᵥ grad (P.s m) x) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hs := mul_le_mul_of_nonneg_left (P.mixed_mono h m l hl x) hdz
  have hq := mul_le_mul_of_nonneg_right (P.p_bound h m x) ((P.gz h m).sign hl x)
  unfold mixF G2
  linarith only [hs,hq]

theorem mix_int (h : Estimates ι k) (l m : ℕ) (R : ℝ) :
    IntegrableOn (P.mixF h l m) (closedBall 0 R) volume :=
  ((((P.T h).cp m).dotProduct ((P.T h).cp m)).mul
    ((P.gz h m).cF l)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Mixed estimate (3.17). The two applications of TW2 are to U+Z and Z, with Z denoting W in the manuscript. -/
theorem mixed (h : Estimates ι k) (l : ℕ) (hl : l+2 ≤ k) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, ∀ m, (∫ x in closedBall 0 R, P.mixF h l m x) ≤ C := by
  obtain ⟨C,hC,hW⟩ := h.weighted l hl
  let K := C * R ^ (N - 2*l - 2)
  let L := av (P.U+P.V) (2*R)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2 * (K * (2*L)^(l+2)) + 8 * (K * L^(l+2)), fun m => ?_⟩
  have hz := P.av_z h m (show 0 < 2*R by positivity)
  have hs := (P.av_s h m (2*R)).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have h1 := (hW _ (P.gs h m) R hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (av_nonneg _ _) hs _) hK)
  have h2 := (hW _ (P.gz h m) R hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (av_nonneg _ _) hz _) hK)
  have hS := (((P.gs h m).cG l).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 R)).const_mul 2
  have hZ := (((P.gz h m).cG l).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 R)).const_mul 8
  apply (integral_mono (P.mix_int h l m R) (hS.add hZ) (P.mixed_pointwise h m l (by omega))).trans
  erw [integral_add hS hZ, integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))

theorem weight_bound (h : Estimates ι k) (i : ℕ) (hi : i+2 ≤ k) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, ∀ m, 0 < i →
      (∫ x in closedBall 0 R, weight ((P.T h).A m x) ((P.T h).p m x) (i-1)) ≤ C := by
  by_cases hs : 0 < i
  · obtain ⟨C,hC⟩ := P.mixed h (i-1) (by omega) hr
    obtain ⟨D,hD⟩ := P.mixed h i hi hr
    refine ⟨C+D, fun m _ => ?_⟩
    have he (x : Y) : weight ((P.T h).A m x) ((P.T h).p m x) (i-1) =
        P.mixF h (i-1) m x + P.mixF h i m x := by
      rw [weight, Nat.sub_add_cancel hs, mul_add]
      rfl
    simp_rw [he]
    rw [integral_add (P.mix_int h (i-1) m R) (P.mix_int h i m R)]
    exact add_le_add (hC m) (hD m)
  exact ⟨0, fun _ hh => (hs hh).elim⟩

theorem energy_int (h : Estimates ι k) (j m : ℕ) {K : Set Y} (hK : IsCompact K) :
    IntegrableOn ((P.T h).E j m) K volume :=
  (continuous_energy ((P.T h).ca m) ((P.T h).cp m) ((P.T h).cz m)
    (fun x => ((P.T h).hz m x).ne) j).continuousOn.integrableOn_compact hK

theorem energy_dom (h : Estimates ι k) (j : ℕ) (hj : j+1 ≤ k) (m : ℕ)
    {K : Set Y} (hK : IsCompact K) :
    2 * (∫ x in K, (P.T h).E j m x) ≤ ∫ x in K, F (j+1) (P.w m) x := by
  rw [← integral_const_mul]
  exact integral_mono ((P.energy_int h j m hK).const_mul _)
    (((P.gw h m).cF _).continuousOn.integrableOn_compact hK) (P.top h m j hj)

/-- The upper growth (3.19) is uniform in the approximation index. -/
theorem growth (h : Estimates ι k) (i : ℕ) (hi : i+1 ≤ k) :
    ∃ C : ℝ, ∀ m R, 1 ≤ R →
      mass volume (closedBall 0) ((P.T h).E i) m R ≤ C * R ^ (N - 2*(i+1)) := by
  obtain ⟨C,hC,hM⟩ := h.mass (i+1) (by omega) hi
  refine ⟨C * (2 * av (P.U+P.V) 1) ^ (i+1) / 2, fun m R hr => ?_⟩
  have hr' : 0 < R := by linarith
  have hz := (h.mean _ (P.gz h m) 1 (2*R) zero_lt_one (by linarith)).trans (P.av_z h m zero_lt_one)
  have hw := (P.av_w h m (2*R)).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have ht := ((P.energy_dom h i hi m (isCompact_closedBall 0 R)).trans
    (hM _ (P.gw h m) R hr')).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (av_nonneg _ _) hw _) (by positivity))
  unfold mass
  linarith only [ht]

theorem compact (h : Estimates ι k) (i : ℕ) (hi : i+2 ≤ k) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, ∀ m,
      (∫ x in closedBall 0 R, (P.T h).E (i+1) m x) ≤ C ∧
      (∫ x in closedBall 0 R, MatrixPart.sigma ((P.T h).A m x) (i+1)) ≤ C ∧
      (0 < i → (∫ x in closedBall 0 R, weight ((P.T h).A m x) ((P.T h).p m x) (i-1)) ≤ C) := by
  obtain ⟨C,hC,hM⟩ := h.mass (i+1) (by omega) (by omega)
  obtain ⟨D,hD,hM'⟩ := h.mass (i+2) (by omega) hi
  obtain ⟨E,hE⟩ := P.weight_bound h i hi hr
  let L := av (P.U+P.V) (2*R)
  let A := C * R ^ (N - 2*(i+1)) * L^(i+1)
  let B := D * R ^ (N - 2*(i+2)) * (2*L)^(i+2) / 2
  refine ⟨max B (max A E), fun m => ?_⟩
  have hz := P.av_z h m (show 0 < 2*R by positivity)
  have hw := (P.av_w h m (2*R)).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have h₁ := ((P.energy_dom h (i+1) hi m (isCompact_closedBall 0 R)).trans
    (hM' _ (P.gw h m) R hr)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (av_nonneg _ _) hw _) (by positivity))
  have h₂ := (hM _ (P.gz h m) R hr).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (av_nonneg _ _) hz _) (by positivity))
  refine ⟨le_trans ?_ (le_max_left _ _), h₂.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun hp => (hE m hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  dsimp [B, L]
  linarith only [h₁]

end Pair

/-- Classical properties of the polarized Newton tensor
S(A,H) = Tⱼ[H,A,…,A]. The second argument is linear. -/
structure TensorLaws (ι : Type*) [Fintype ι] [DecidableEq ι] (k j : ℕ) where
  S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ →
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ →ₗ[ℝ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ
  diag : ∀ A, Adm k A → S A A = tensor A j
  rank : ∀ A, Adm k A → ∀ p, (j : ℝ) • S A (vecMulVec p p) = dTensor A p j
  pos : ∀ A B, Adm k A → Adm k B → (S A B).PosSemidef
  smooth : ∀ f g, good k f → good k g → ∀ i l,
    ContDiff ℝ 1 (fun x => S (H f x) (H g x) i l)
  div : ∀ f g, good k f → good k g → ∀ x,
    columnDiv axis (fun i l y => S (H f y) (H g y) i l) x = 0

namespace Pair
variable (P : Pair ι k)

def ratio (m : ℕ) : Y → ℝ := P.u m / P.z m

theorem ratio_c (h : Estimates ι k) (m : ℕ) : ContDiff ℝ 1 (P.ratio m) :=
  ((P.hu m).1.div (P.gz h m).1 (fun x => ((P.gz h m).2.1 x).ne)).of_le (by norm_num)

theorem ratio_d (h : Estimates ι k) (m : ℕ) (x : Y) (i : J) :
    fderiv ℝ (P.ratio m) x (axis i) = (P.T h).p m x i / (P.T h).Z m x := by
  have hz := P.gz h m
  have hprod : P.ratio m * P.z m = P.u m := funext fun y =>
    div_mul_cancel₀ (P.u m y) (hz.2.1 y).ne
  have hd := fderiv_mul ((P.ratio_c h m).differentiable one_ne_zero x) (hz.diff x)
  rw [hprod] at hd
  change _ = Step.Data.numerator (P.u m) (P.v m) x i / P.z m x
  rw [Step.Data.numerator, coordinate, hd, eq_div_iff (hz.2.1 x).ne]
  change _ = (P.ratio m x * grad (P.z m) x i +
      P.z m x * fderiv ℝ (P.ratio m) x (axis i)) - P.ratio m x * grad (P.z m) x i
  ring

variable {j : ℕ}
def field (S : TensorLaws ι k j) (m : ℕ) (g : Y → ℝ) (i l : J) (x : Y) :=
  S.S (H (P.z m) x) (H g x) i l

/-- The representation used before the divergence calculation of Lemma 3.3. -/
theorem field_identity (h : Estimates ι k) (S : TensorLaws ι k j) (m : ℕ)
    (i l : J) (x : Y) :
    (P.T h).B j m i l x = (j : ℝ)/2 * (P.field S m (P.w m) i l x -
      (1+(1-P.ratio m x)^2)*P.field S m (P.u m) i l x -
      (1+P.ratio m x^2)*P.field S m (P.v m) i l x) := by
  let A := H (P.z m) x
  let p := Step.Data.numerator (P.u m) (P.v m) x
  have hrank := S.rank A ((P.gz h m).2.2 x) p
  have hW := hess_W (P.hu m).two (P.hv m).two x (add_neg ((P.hu m).2.1 x) ((P.hv m).2.1 x))
  change (|P.u m x + P.v m x|⁻¹ • dTensor A p j) i l =
    (j : ℝ)/2 * (S.S A (H (W (P.u m) (P.v m)) x) i l -
    Chain.a (P.u m x) (P.v m x) * S.S A (H (P.u m) x) i l -
    Chain.b (P.u m x) (P.v m x) * S.S A (H (P.v m) x) i l)
  rw [hW, ← hrank, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  dsimp only [p]
  ring

theorem smooth_field (h : Estimates ι k) (S : TensorLaws ι k j) (m : ℕ) (i l : J) :
    ContDiff ℝ 1 ((P.T h).B j m i l) := by
  rw [funext (P.field_identity h S m i l)]
  have hc := P.ratio_c h m
  have hf {g : Y → ℝ} (hg : good k g) : ContDiff ℝ 1 (P.field S m g i l) :=
    S.smooth _ _ (P.gz h m) hg i l
  exact contDiff_const.mul (((hf (P.gw h m)).sub ((contDiff_const.add
    ((contDiff_const.sub hc).pow 2)).mul (hf (P.hu m)))).sub
    ((contDiff_const.add (hc.pow 2)).mul (hf (P.hv m))))

theorem polarized (h : Estimates ι k) (S : TensorLaws ι k j) (m : ℕ) (x : Y) :
    Polarized ((P.T h).A m x) ((P.T h).p m x) ((P.T h).Z m x) j ((P.T h).D j m x) := by
  have hz := P.gz h m
  have hw := P.gw h m
  have hu := P.hu m
  have hv := P.hv m
  have hc {g : Y → ℝ} (hg : good k g) (i l : J) :
      DifferentiableAt ℝ (P.field S m g i l) x :=
    (S.smooth _ _ hz hg i l).differentiable one_ne_zero x
  obtain ⟨hr, hr', _⟩ := Chain.weights _ _ (hu.2.1 x) (hv.2.1 x)
  have ha := hz.2.2 x
  refine polarized_of_fields axis (hc hw) (hc hu) (hc hv)
    (S.div _ _ hz hw x) (S.div _ _ hz hu x) (S.div _ _ hz hv x)
    ((P.ratio_c h m).differentiable one_ne_zero x) (P.ratio_d h m x) ⟨hr.le, hr'.le⟩
    (P.field_identity h S m) ?_ (S.pos _ _ ha (hu.2.2 x))
    (S.pos _ _ ha (hv.2.2 x)) ?_
  · have ht := ha.1
    ext i l
    obtain ⟨a,rfl⟩ := (idx ι).surjective i
    obtain ⟨b,rfl⟩ := (idx ι).surjective l
    exact congrArg (fun T => T a b) ht
  · change S.S (H (P.z m) x) (H (P.u m) x) + S.S (H (P.z m) x) (H (P.v m) x) =
      tensor (H (P.z m) x) j
    rw [← map_add, ← hess_sum hu.two hv.two]
    exact S.diag _ ha

theorem bounds (h : Estimates ι k) (hn : 2*k ≤ N) {i : ℕ} (hi : i < k-1)
    (S : TensorLaws ι k (i+1)) : (P.T h).Bounds i := by
  have hm : i+2 ≤ k := by omega
  refine ⟨?_, ?_, P.smooth_field h S, P.polarized h S, P.growth h i (by omega), P.compact h i hm⟩
  · rw [Fintype.card_sum, Fintype.card_unit] at hn
    omega
  · intro m x
    have hc := adm_closure (show k ≤ N by omega) ((P.gz h m).2.2 x)
    exact closure_mono (s := {A | cone k A}) (t := {A | cone (i+2) A})
      (fun _ hb => ⟨hb.1, fun l hl => hb.2 l (hl.trans hm)⟩) hc

theorem w_lim :
    ∀ᵐ x ∂volume, Tendsto (fun m => P.w m x) atTop (𝓝 (W P.U P.V x)) := by
  filter_upwards [P.lim] with x hx
  have ht := hx.2.2.1
  have hs := hx.2.2.2
  exact (ht.add hs).add ((ht.mul hs).div (ht.add hs) (add_neg hx.1 hx.2.1).ne)

theorem w_envelope : ∀ᵐ x ∂volume, ∀ m, |P.w m x| ≤ 2 * |(P.U+P.V) x| := by
  filter_upwards [ae_all_iff.mpr P.z_le] with x hx
  exact fun m => (P.bound m x).1.trans (mul_le_mul_of_nonneg_left (hx m) (by norm_num))

end Pair

/-- The classical smooth density and the compact upper bound from weak
continuity in TW2. Values of the operator are taken on representatives
modulo equality almost everywhere with respect to volume. -/
structure MeasureLaw (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (μ : (EuclideanSpace ℝ (Unit ⊕ ι) → ℝ) → Measure (EuclideanSpace ℝ (Unit ⊕ ι))) : Prop where
  smooth : ∀ f, good k f → IsFiniteMeasureOnCompacts (μ f) ∧
    ∀ K, IsCompact K → (μ f).real K = ∫ x in K, F k f x
  weak : ∀ (f : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → ℝ) (g : EuclideanSpace ℝ (Unit ⊕ ι) → ℝ),
    (∀ m, good k (f m)) → Measurable g → LocallyIntegrable g volume →
    LocalL1 volume (fun m x => ↑(f m x)) (fun x => ↑(g x)) →
    IsFiniteMeasureOnCompacts (μ g) ∧ UpperOnCompacts (fun m => μ (f m)) (μ g)

omit [DecidableEq ι] in
/-- The bound on G in the proof of Lemma 3.1 gives local L¹ convergence of the composites.
This step uses only dominated convergence. -/
theorem local_limit {f : ℕ → Y → ℝ} {g b : Y → ℝ} (hf : ∀ m, Continuous (f m))
    (hg : Measurable g) (hb : ∀ R > 0, IntegrableOn b (closedBall 0 R) volume)
    (hdom : ∀ᵐ x ∂volume, ∀ m, |f m x| ≤ b x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun m => f m x) atTop (𝓝 (g x))) :
    LocallyIntegrable g volume ∧ LocalL1 volume (fun m x => ↑(f m x)) (fun x => ↑(g x)) := by
  have hi : LocallyIntegrable b volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (hb (max R 1) (by positivity)).mono_set
      (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))
  have hgb : ∀ᵐ x ∂volume, |g x| ≤ b x := by
    filter_upwards [hdom, hlim] with x hx ht
    exact le_of_tendsto ht.abs (Eventually.of_forall hx)
  have gi : LocallyIntegrable g volume := by
    refine locallyIntegrable_iff.mpr fun K hK =>
      (hi.integrableOn_isCompact hK).mono' hg.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using ae_restrict_of_ae (s := K) hgb
  refine ⟨gi, ?_⟩
  intro K hK
  have h0 : Tendsto (fun m => ∫ x in K, |f m x - g x|) atTop (𝓝 0) := by
    have hl := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict K) (F := fun m x => |f m x - g x|) (f := fun _ => 0)
      (fun x => 2 * b x)
      (fun m => (continuous_abs.measurable.comp ((hf m).measurable.sub hg)).aestronglyMeasurable)
      ((hi.integrableOn_isCompact hK).const_mul 2)
    have he : ∀ m, ∀ᵐ x ∂volume.restrict K, ‖|f m x - g x|‖ ≤ 2 * b x := by
      intro m
      apply ae_restrict_of_ae
      filter_upwards [hdom, hgb] with x hx hy
      rw [Real.norm_eq_abs, abs_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hx m) hy)
    have ht : ∀ᵐ x ∂volume.restrict K, Tendsto (fun m => |f m x - g x|) atTop (𝓝 0) := by
      apply ae_restrict_of_ae
      filter_upwards [hlim] with x hx
      simpa using (hx.sub_const (g x)).abs
    simpa using hl he ht
  have ht := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr (fun m => ?_)
  simp only [EReal.toReal_coe]
  exact ofReal_integral_eq_lintegral_ofReal
    (((hf m).continuousOn.integrableOn_compact hK).sub (gi.integrableOn_isCompact hK)).abs
    (Eventually.of_forall fun _ => abs_nonneg _)

/-- Passage from the classical compact upper bound to the real-valued
inequality used in the energy argument. -/
theorem MeasureLaw.upper {μ : (Y → ℝ) → Measure Y} (hm : MeasureLaw ι k μ)
    (f : ℕ → Y → ℝ) (g b : Y → ℝ) (hf : ∀ m, good k (f m))
    (hg : Measurable g) (hb : ∀ R > 0, IntegrableOn b (closedBall 0 R) volume)
    (hdom : ∀ᵐ x ∂volume, ∀ m, |f m x| ≤ b x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun m => f m x) atTop (𝓝 (g x))) :
    IsFiniteMeasureOnCompacts (μ g) ∧
    ∀ K, IsCompact K → ∀ ε : ℝ, (μ g).real K < ε → ∀ᶠ m in atTop, (μ (f m)).real K < ε := by
  obtain ⟨hi, hl⟩ := local_limit (fun m => (hf m).1.continuous) hg hb hdom hlim
  obtain ⟨hfin, hupper⟩ := hm.weak f g hf hg hi hl
  let : IsFiniteMeasureOnCompacts (μ g) := hfin
  refine ⟨hfin, ?_⟩
  intro K hK ε hε
  have h : μ g K < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (hK.measure_lt_top.ne)).mpr hε
  filter_upwards [((limsup_le_iff).mp (hupper K hK)) _ h] with m hm'
  exact ENNReal.toReal_lt_of_lt_ofReal hm'

namespace Pair
variable (P : Pair ι k)

/-- Proportionality of the two limits, assuming only classical facts
about single-function estimates, tensors, convergence, and existence
of smooth approximations decreasing to −∞ at the charged poles. -/
theorem proportional (h : Estimates ι k) (hk : 2 ≤ k) (hn : 2*k ≤ N)
    (S : ∀ j, 1 ≤ j → j < k → TensorLaws ι k j)
    {μ : (Y → ℝ) → Measure Y} (hm : MeasureLaw ι k μ)
    (hu : Measurable P.U) (hv : Measurable P.V)
    (hpoles : ∀ᵐ x ∂μ (W P.U P.V), Tendsto (fun m => P.z m x) atTop atBot) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, P.U x = c * P.V x := by
  have hw : Measurable (W P.U P.V) :=
    (hu.add hv).add ((hu.mul hv).div (hu.add hv))
  obtain ⟨hfin, hupper⟩ := hm.upper P.w (W P.U P.V) (fun x => 2 * |(P.U + P.V) x|)
    (P.gw h) hw (fun R hr => (P.localInt R hr).abs.const_mul 2) P.w_envelope P.w_lim
  let : IsFiniteMeasureOnCompacts (μ (W P.U P.V)) := hfin
  let : ∀ m, IsFiniteMeasureOnCompacts (μ (P.w m)) :=
    fun m => (hm.smooth _ (P.gw h m)).1
  refine (P.T h).proportional hk hn (fun i hi =>
      P.bounds h hn hi (S (i+1) (by omega) (by omega)))
    (μ := μ (W P.U P.V)) (ν := fun m => μ (P.w m)) (u := P.u) (v := P.v) hu hv
    (fun m => ⟨(P.hu m).1.of_le (by norm_num), (P.hv m).1.of_le (by norm_num)⟩)
    (fun m x => ⟨(P.hu m).2.1 x, (P.hv m).2.1 x⟩) rfl P.lim hupper hpoles ?_ (fun m => rfl)
  intro m K hK
  rw [(hm.smooth _ (P.gw h m)).2 K hK]
  simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
    P.energy_dom h (k-1) (by omega) m hK

end Pair
end
end Hessian.ClassicalBounds
