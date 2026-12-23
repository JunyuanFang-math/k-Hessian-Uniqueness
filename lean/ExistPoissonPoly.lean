import ExistLocalDef
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Analytic.Uniqueness
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Verified.Poisson
open SmoothIBP
variable {n m l : ℕ} {u v : Point n → ℝ}

open scoped Pointwise

def generators (n : ℕ) : Set (Point n → ℝ) :=
  insert 1 (range fun i : Fin n => fun x : Point n => x i)

def P (n m : ℕ) : Submodule ℝ (Point n → ℝ) :=
  (Submodule.span ℝ (generators n)) ^ m

instance P_finite (n m : ℕ) : FiniteDimensional ℝ (P n m) := by
  unfold P
  rw [Submodule.span_pow]
  apply FiniteDimensional.span_of_finite
  have hg : (generators n).Finite := (finite_range _).insert _
  induction m with
  | zero => rw [pow_zero]; exact finite_singleton _
  | succ m ih => rw [pow_succ]; exact ih.mul hg

theorem P_mul (hu : u ∈ P n m) (hv : v ∈ P n l) : u * v ∈ P n (m+l) := by
  unfold P
  rw [pow_add]
  exact Submodule.mul_mem_mul hu hv

theorem P_mono : Monotone (P n) := by
  refine monotone_nat_of_le_succ fun m u hu => ?_
  have h : (1 : Point n → ℝ) ∈ P n 1 := by
    rw [P,pow_one]
    exact Submodule.subset_span (mem_insert _ _)
  simpa only [mul_one] using P_mul hu h

theorem P_const (n m : ℕ) (c : ℝ) : (fun _ : Point n => c) ∈ P n m := by
  apply P_mono (Nat.zero_le m)
  rw [P,pow_zero,Submodule.mem_one]
  exact ⟨c,rfl⟩

theorem P_coord (i : Fin n) : (fun x : Point n => x i) ∈ P n 1 := by
  rw [P,pow_one]
  exact Submodule.subset_span (mem_insert_of_mem _ ⟨i,rfl⟩)

theorem D_add {i : Fin n} (hu : AnalyticOnNhd ℝ u univ) (hv : AnalyticOnNhd ℝ v univ) :
    D i (u+v) = D i u + D i v := by
  funext x
  unfold D
  rw [fderiv_add (hu x trivial).differentiableAt (hv x trivial).differentiableAt]
  rfl

theorem regular (hu : u ∈ P n (m+1)) :
    AnalyticOnNhd ℝ u univ ∧ ∀ i, D i u ∈ P n m := by
  have ha (x y : Point n → ℝ) (d : ℕ)
      (hx : AnalyticOnNhd ℝ x univ ∧ ∀ i, D i x ∈ P n d)
      (hy : AnalyticOnNhd ℝ y univ ∧ ∀ i, D i y ∈ P n d) :
      AnalyticOnNhd ℝ (x+y) univ ∧ ∀ i, D i (x+y) ∈ P n d :=
    ⟨hx.1.add hy.1,fun i => by rw [D_add hx.1 hy.1]; exact (P n d).add_mem (hx.2 i) (hy.2 i)⟩
  have hbase (x : Point n → ℝ) (hx : x ∈ P n 1) :
      AnalyticOnNhd ℝ x univ ∧ ∀ i, D i x ∈ P n 0 := by
    rw [P,pow_one] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨j,rfl⟩
      · refine ⟨analyticOnNhd_const,fun i => ?_⟩
        change D i (fun _ : Point n => (1 : ℝ)) ∈ P n 0
        unfold D
        simpa only [fderiv_const_apply,zero_apply] using P_const n 0 0
      · let e : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj j
        refine ⟨e.analyticOnNhd _,fun i => ?_⟩
        change D i e ∈ P n 0
        unfold D
        simpa only [ContinuousLinearMap.fderiv] using P_const n 0 (e (Pi.single i 1))
    | zero =>
      refine ⟨analyticOnNhd_const,fun i => ?_⟩
      change D i (fun _ : Point n => (0 : ℝ)) ∈ P n 0
      unfold D
      simpa only [fderiv_const_apply,zero_apply] using P_const n 0 0
    | add x y _ _ hx hy => exact ha x y 0 hx hy
    | smul a x _ hx =>
      refine ⟨(analyticOnNhd_const (v := a)).smul hx.1,fun i => ?_⟩
      have hd : D i (a • x) = a • D i x := by unfold D; rw [fderiv_const_smul_field]; rfl
      rw [hd]
      exact (P n 0).smul_mem a (hx.2 i)
  induction m generalizing u with
  | zero => exact hbase u hu
  | succ m ih =>
    have hpow : P n (m+1+1) = P n (m+1) * P n 1 := by simp [P,pow_succ]
    rw [hpow] at hu
    refine Submodule.mul_induction_on hu ?_ (fun x y => ha x y (m+1))
    intro x hx y hy
    have hx' := ih hx
    have hy' := hbase y hy
    refine ⟨hx'.1.mul hy'.1, fun i => ?_⟩
    have hd : D i (x*y) = x * D i y + D i x * y :=
      funext (D_mul hx'.1.contDiff hy'.1.contDiff i)
    rw [hd]
    exact (P n (m+1)).add_mem (P_mul (m := m+1) (l := 0) hx (hy'.2 i)) (P_mul (hx'.2 i) hy)

theorem analytic (hu : u ∈ P n m) : AnalyticOnNhd ℝ u univ :=
  (regular (P_mono (Nat.le_succ m) hu)).1

theorem laplace_mem (hu : u ∈ P n (m+2)) : F 1 u ∈ P n m := by
  have he : F 1 u = ∑ i : Fin n, D i (D i u) := by
    ext x
    simp only [F,Sigma.sigma_one,Matrix.trace,Matrix.diag_apply,Finset.sum_apply,
      D_D (analytic hu).contDiff]
  rw [he]
  exact (P n m).sum_mem fun i _ => (regular ((regular hu).2 i)).2 i

def algebra (n : ℕ) : Subalgebra ℝ C(Point n, ℝ) where
  carrier := {f | ∃ m, (f : Point n → ℝ) ∈ P n m}
  zero_mem' := ⟨0,(P n 0).zero_mem⟩
  one_mem' := ⟨0,P_const n 0 1⟩
  add_mem' := by
    rintro f g ⟨m,hm⟩ ⟨l,hl⟩
    exact ⟨max m l,(P n _).add_mem (P_mono (le_max_left _ _) hm) (P_mono (le_max_right _ _) hl)⟩
  mul_mem' := by
    rintro f g ⟨m,hm⟩ ⟨l,hl⟩
    exact ⟨m+l,P_mul hm hl⟩
  algebraMap_mem' c := ⟨0,P_const n 0 c⟩

theorem approx {K : Set (Point n)} (hc : IsCompact K) (hu : Continuous u) {ε : ℝ}
    (he : 0 < ε) : ∃ m, ∃ f : Point n → ℝ, f ∈ P n m ∧ ∀ x ∈ K, |f x - u x| < ε := by
  have hsep : (algebra n).SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨_,⟨⟨_, continuous_apply i⟩,⟨1,P_coord i⟩,rfl⟩,hi⟩
  obtain ⟨f,⟨m,hm⟩,hf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨u,hu⟩ hc he
  exact ⟨m,f,hm,fun x hx => (Real.norm_eq_abs _).symm.trans_lt (hf x hx)⟩

theorem lap_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    F 1 (u+v) = F 1 u + F 1 v := by
  have hd : fderiv ℝ (u+v) = fderiv ℝ u + fderiv ℝ v :=
    funext fun x => fderiv_add (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)
  funext x
  have h1 := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h2 := (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hh : hessian (u+v) x = hessian u x + hessian v x := by
    unfold hessian
    rw [hd, fderiv_add h1 h2]
    rfl
  simp only [F,hh,Sigma.sigma_one,Matrix.trace_add,Pi.add_apply]

theorem lap_smul (c : ℝ) (u : Point n → ℝ) : F 1 (c • u) = c • F 1 u := by
  funext x
  simp only [F,Homogeneity.d2,Sigma.sigma_one,Matrix.trace_smul,Pi.smul_apply]

def operator (m : ℕ) {q : Point n → ℝ} (hq : q ∈ P n 2) : P n m →ₗ[ℝ] P n m where
  toFun u := ⟨F 1 (u.val * q),laplace_mem (P_mul u.property hq)⟩
  map_add' u v := by
    apply Subtype.ext
    change F 1 ((u.val + v.val) * q) = F 1 (u.val * q) + F 1 (v.val * q)
    rw [add_mul,lap_add (analytic (P_mul u.property hq)).contDiff
      (analytic (P_mul v.property hq)).contDiff]
  map_smul' c u := by
    apply Subtype.ext
    change F 1 ((c • u.val) * q) = c • F 1 (u.val * q)
    rw [smul_mul_assoc,lap_smul]

end Hessian.Verified.Poisson
