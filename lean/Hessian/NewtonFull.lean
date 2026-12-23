import Hessian.Newton

/-! Full polarization of the Newton tensor and its column divergence.
The mixed tensor with j independent arguments is the normalized j-th
differential at zero. We differentiate the contraction identity of
NewtonDiv in the space of symmetric matrices. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff
open Hessian.MatrixPart
noncomputable section
namespace Hessian.Newton

section General
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {j : ℕ} {F : V → ℝ}

def pol (j : ℕ) (F : V → ℝ) : V [×j]→L[ℝ] ℝ :=
  (j.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ j F 0

theorem pol_symm (hf : ContDiff ℝ ω F) (A : Fin j → V) (π : Equiv.Perm (Fin j)) :
    pol j F (A ∘ π) = pol j F A := by
  simp only [pol, _root_.smul_apply,
    hf.contDiffAt.iteratedFDeriv_comp_perm]

theorem pol_diag (hf : ContDiff ℝ ω F) (A : V)
    (hom : ∀ t : ℝ, t ≠ 0 → F (t • A) = t ^ j * F A) :
    pol j F (fun _ => A) = F A := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ A
  have he : F ∘ L = fun t : ℝ => F A * t^j := by
    have hh (t : ℝ) (ht : t ≠ 0) : (F ∘ L) t = F A * t^j :=
      (hom t ht).trans (mul_comm _ _)
    have hh0 := tendsto_nhds_unique_of_eventuallyEq
      (((hf.continuous.comp L.continuous).continuousAt (x := 0)).continuousWithinAt
        (s := Set.Ioi 0))
      ((continuous_const.mul (continuous_id.pow j)).continuousAt.continuousWithinAt)
      (show (F ∘ L) =ᶠ[𝓝[>] (0:ℝ)] (fun t => F A * t ^ j) by
        filter_upwards [self_mem_nhdsWithin] with t ht using hh t (ne_of_gt ht))
    funext t
    rcases eq_or_ne t 0 with rfl | h
    · exact hh0
    exact hh t h
  have hd : iteratedDeriv j (F ∘ L) 0 = F A * (j.factorial:ℝ) := by
    rw [he, iteratedDeriv_const_mul _ (contDiffAt_id.pow j), iteratedDeriv_pow,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf 0 le_top,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero] at hd
  simp only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  rw [pol,_root_.smul_apply,smul_eq_mul,hd, mul_comm (F A),
    inv_mul_cancel_left₀ (by positivity)]

theorem pol_fun_diff (P : V [×j]→L[ℝ] ℝ) {g : Fin j → X → V} {x : X}
    (h : ∀ a, DifferentiableAt ℝ (g a) x) (d : X) :
    fderiv ℝ (fun y => P (fun a => g a y)) x d =
      ∑ a, P (Function.update (fun b => g b x) a (fderiv ℝ (g a) x d)) := by
  have h1 := hasFDerivAt_pi.mpr (fun a => (h a).hasFDerivAt)
  have h2 := ((P.hasFDerivAt _).comp x h1).fderiv
  exact (congrArg (fun L : X →L[ℝ] ℝ => L d) h2).trans (P.linearDeriv_apply _ _)

theorem pol_update (hf : ContDiff ℝ ω F) (A : Fin j → V) (B : V)
    (a b : Fin j) : pol j F (Function.update A a B) =
    pol j F (Function.update (A ∘ Equiv.swap a b) b B) := by
  rw [← pol_symm hf (Function.update A a B) (Equiv.swap a b), Function.update_comp_equiv]
  simp

theorem pol_first (hf : ContDiff ℝ ω F)
    (hom : ∀ A, ∀ t : ℝ, t ≠ 0 → F (t • A) = t ^ j * F A)
    (A B : V) (i : Fin j) :
    fderiv ℝ F A B = (j:ℝ) * pol j F (Function.update (fun _ => A) i B) := by
  have hd := pol_fun_diff (x := A) (g := fun _ => id) (pol j F)
    (fun _ => differentiableAt_id) B
  have he : (fun y => pol j F (fun _ => id y)) = F := funext fun y =>
    pol_diag hf y (hom y)
  rw [he] at hd
  have hu (a : Fin j) : pol j F (Function.update (fun _ => A) a B) =
      pol j F (Function.update (fun _ => A) i B) :=
    pol_update hf (fun _ => A) B a i
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq, hu, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  exact hd


/-- Differentiate a first-order contraction along symmetric directions. -/
theorem pol_last {I : Type*} [Fintype I] (f : I → V → ℝ)
    (hf : ∀ i, ContDiff ℝ ω (f i)) (U : I → V) (P : V →L[ℝ] V)
    (h0 : ∀ x, ∑ i, fderiv ℝ (f i) (P x) (U i) = 0)
    (A : Fin (j+1) → V) (ha : ∀ b, P (A b) = A b) :
    ∑ i, pol (j+1) (f i) (Function.update A (Fin.last j) (U i)) = 0 := by
  let ev (i : I) := ContinuousLinearMap.apply ℝ ℝ (U i)
  let G (i : I) := ev i ∘ fderiv ℝ (f i)
  have ds (i : I) : ContDiff ℝ j (fderiv ℝ (f i)) :=
    (hf i).fderiv_right le_top
  have gs (i : I) : ContDiff ℝ j (G i) := (ev i).contDiff.comp (ds i)
  have he : (fun x => ∑ i, (G i ∘ P) x) = (0 : V → ℝ) := funext h0
  have hz := congrArg (fun h : V → ℝ => iteratedFDeriv ℝ j h 0 (Fin.init A)) he
  rw [iteratedFDeriv_zero,
    iteratedFDeriv_fun_sum_apply (f := fun i => G i ∘ P)
      (fun i _ => ((gs i).comp P.contDiff).contDiffAt), _root_.sum_apply] at hz
  have heq (i : I) : iteratedFDeriv ℝ j (G i ∘ P) 0 (Fin.init A) =
      iteratedFDeriv ℝ (j+1) (f i) 0 (Function.update A (Fin.last j) (U i)) := by
    rw [P.iteratedFDeriv_comp_right (gs i) _ le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
    rw [show (fun b => P (Fin.init A b)) = Fin.init A from funext fun b => ha b.castSucc]
    unfold G
    rw [(ev i).iteratedFDeriv_comp_left (ds i).contDiffAt le_rfl,
      iteratedFDeriv_succ_apply_right, Fin.init_update_last, Function.update_self]
    rfl
  simp_rw [heq] at hz
  simp only [pol, _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz,
    Pi.zero_apply, _root_.zero_apply, mul_zero]

theorem pol_kill {I : Type*} [Fintype I] (f : I → V → ℝ)
    (hf : ∀ i, ContDiff ℝ ω (f i)) (U : I → V) (P : V →L[ℝ] V)
    (h0 : ∀ x, ∑ i, fderiv ℝ (f i) (P x) (U i) = 0)
    (A : Fin j → V) (ha : ∀ b, P (A b) = A b) (a : Fin j) :
    ∑ i, pol j (f i) (Function.update A a (U i)) = 0 := by
  cases j with
  | zero => exact Fin.elim0 a
  | succ m =>
    apply Eq.trans _ (pol_last f hf U P h0 (A ∘ Equiv.swap a (Fin.last m)) (fun b => ha _))
    exact Finset.sum_congr rfl fun i _ => pol_update (hf i) A (U i) a _

end General

section Full
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

theorem sigma_analytic (k : ℕ) : ContDiff ℝ ω (fun A : M => MatrixPart.sigma A k) := by
  simp only [MatrixPart.sigma, pencil, coeff_det_one_add_X_smul_eq_sum_minors]
  simp only [det_apply']
  refine ContDiff.sum fun s _ => ContDiff.sum fun π _ => contDiff_const.mul ?_
  apply contDiff_prod
  intro i _
  exact (entry (π i).val i.val).contDiff

theorem form_analytic (p : ι → ℝ) (j : ℕ) :
    ContDiff ℝ ω (fun A : M => newtonForm A p j) := by
  simp_rw [newtonForm_eq]
  exact ((sigma_analytic _).comp (contDiff_id.add contDiff_const)).sub (sigma_analytic _)

theorem analytic (j : ℕ) (i l : ι) : ContDiff ℝ ω (component j i l) := by
  unfold component tensor polar
  simp only [Matrix.of_apply]
  exact (((form_analytic _ _).sub (form_analytic _ _)).sub (form_analytic _ _)).div_const _


theorem component_hom (j : ℕ) (i l : ι) (A : M) (c : ℝ) (hc : c ≠ 0) :
    component j i l (c • A) = c ^ j * component j i l A := by
  unfold component
  rw [homogeneous j A c hc]
  rfl

def full {j : ℕ} (A : Fin j → M) : M :=
  Matrix.of fun i l => pol j (component j i l) A

theorem full_diag (j : ℕ) (A : M) : full (j := j) (fun _ => A) = tensor A j := by
  ext i l
  exact pol_diag (analytic j i l) A (component_hom j i l A)

theorem full_symm {j : ℕ} (A : Fin j → M) (π : Equiv.Perm (Fin j)) :
    full (A ∘ π) = full A := by
  ext i l
  exact pol_symm (analytic j i l) A π

theorem full_add {j : ℕ} (A : Fin j → M) (a : Fin j) (B C : M) :
    full (Function.update A a (B+C)) = full (Function.update A a B) +
      full (Function.update A a C) := by
  ext i l
  exact (pol j (component j i l)).map_update_add A a B C

theorem full_smul {j : ℕ} (A : Fin j → M) (a : Fin j) (c : ℝ) (B : M) :
    full (Function.update A a (c • B)) = c • full (Function.update A a B) := by
  ext i l
  exact (pol j (component j i l)).map_update_smul A a c B

theorem full_deriv {j : ℕ} (A B : M) (a : Fin j) :
    DT j A B = (j:ℝ) • full (Function.update (fun _ => A) a B) := by
  ext i l
  exact pol_first (analytic j i l) (component_hom j i l) A B a

theorem full_S {j : ℕ} (A B : M) (a : Fin j) :
    S j A B = full (Function.update (fun _ => A) a B) := by
  have h : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ((Nat.zero_le a.val).trans_lt a.isLt))
  rw [S, LinearMap.smul_apply, full_deriv A B a, inv_smul_smul₀ h]

def sym : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (2:ℝ)⁻¹ • (A + Aᵀ)
    map_add' := by intro A B; ext i l; simp; ring
    map_smul' := by intro c A; ext i l; simp; ring }

omit [DecidableEq ι] in
theorem sym_symm (A : M) : (sym A)ᵀ = sym A := by
  change ((2:ℝ)⁻¹ • (A+Aᵀ))ᵀ = (2:ℝ)⁻¹ • (A+Aᵀ)
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

omit [DecidableEq ι] in
theorem sym_fixed {A : M} (h : Aᵀ=A) : sym A = A := by
  change (2:ℝ)⁻¹ • (A+Aᵀ) = A
  rw [h, ← two_smul ℝ A, inv_smul_smul₀ (by norm_num)]

theorem full_transpose {j : ℕ} (A : Fin j → M) : (full A)ᵀ = full A := by
  ext i l
  have hs : (component j l i : M → ℝ) = component j i l := by
    funext B
    exact congrArg (fun C : M => C i l) (polar_symm (fun w => newtonForm B w j))
  simp only [full, transpose_apply, Matrix.of_apply, hs]

theorem full_smooth {j : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ι → X) (u : Fin j → X → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a)) :
    ContDiff ℝ 1 (fun y => full (fun a => Hess e (u a) y)) := by
  have h : ContDiff ℝ 1 (fun y a => Hess e (u a) y) :=
    contDiff_pi.mpr fun a => Hess_smooth e (hu a)
  exact matrix_smooth fun i l => (pol j (component j i l)).contDiff.comp h

theorem full_div {j : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ι → X) (u : Fin j → X → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a)) (x : X) :
    Divergence.columnDiv e (fun i l y => full (fun a => Hess e (u a) y) i l) x = 0 := by
  funext l
  let g := fun a => Hess e (u a)
  have hg (a : Fin j) : DifferentiableAt ℝ (g a) x :=
    (Hess_smooth e (hu a)).differentiable one_ne_zero x
  change ∑ i, fderiv ℝ (fun y => pol j (component j i l) (fun a => g a y)) x (e i) = (0:ℝ)
  simp_rw [pol_fun_diff _ hg]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  exact pol_kill (fun i => component j i l) (fun i => analytic j i l)
    (fun i => fderiv ℝ (g a) x (e i)) sym
    (fun A => kill_div e x j l (hu a) (sym_symm A))
    (fun b => g b x) (fun b => sym_fixed (Hess_symm e x (hu b))) a

end Full
end Hessian.Newton
