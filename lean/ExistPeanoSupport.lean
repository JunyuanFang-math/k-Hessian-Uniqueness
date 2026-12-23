import ExistConeMean
import Mathlib.Analysis.LocallyConvex.Separation

/-! Affine upper supports for a continuous function after subtracting
a quadratic that controls its second differences. -/
open Set Filter Topology
noncomputable section
namespace Hessian.Verified.Peano
variable {n : ℕ}
local notation "X" => Point n
local notation "L" => Point n →L[ℝ] ℝ

def B (n : ℕ) : Point n →L[ℝ] Point n →L[ℝ] ℝ :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ)

def Q (x : X) : ℝ := B n x x

theorem Q_smooth : ContDiff ℝ 2 (Q (n := n)) := (B n).contDiff.clm_apply contDiff_id

theorem Q_sum (x : X) : Q x = ∑ i : Fin n, (x i)^2 := by
  simp only [Q,B,sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,sq]

theorem Q_ge (x : X) : ‖x‖^2 ≤ Q x := by
  rw [Q_sum]
  have hp : 0 ≤ ∑ i : Fin n, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : ‖x‖ ≤ Real.sqrt (∑ i : Fin n, (x i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (x j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hl).trans_eq (Real.sq_sqrt hp)

theorem Q_second (x h : X) : Q (x+h) + Q (x-h) - 2*Q x = 2*Q h := by
  simp only [Q,map_add,map_sub,add_apply,sub_apply]
  ring

theorem support {v : X → ℝ} (hv : Continuous v)
    (h : ∀ x h, v (x+h) + v (x-h) ≤ 2*v x) (x : X) :
    ∃ p : L, ∀ y, v y ≤ v x + p (y-x) := by
  have hclosed : IsClosed {a : X × ℝ | a.2 ≤ v a.1} :=
    isClosed_le continuous_snd (hv.comp continuous_fst)
  have hc : Convex ℝ {a : X × ℝ | a.2 ≤ v a.1} := by
    apply ConeMean.convex_of_closed hclosed
    rintro ⟨a,s⟩ hs ⟨b,t⟩ ht
    change s ≤ v a at hs
    change t ≤ v b at ht
    change (1/2:ℝ) * (s+t) ≤ v ((1/2:ℝ) • (a+b))
    have hmid := h ((1/2:ℝ) • (a+b)) ((1/2:ℝ) • (a-b))
    rw [show (1/2:ℝ) • (a+b)+(1/2:ℝ) • (a-b) = a by module,
        show (1/2:ℝ) • (a+b)-(1/2:ℝ) • (a-b) = b by module] at hmid
    linarith
  have hc' : Convex ℝ {a : X × ℝ | a.2 < v a.1} := by
    rintro ⟨a,s⟩ hs ⟨b,t⟩ ht α β hα hβ hab
    change s < v a at hs
    change t < v b at ht
    have hmid := hc (show (a,v a) ∈ _ by simp) (show (b,v b) ∈ _ by simp)
      hα hβ hab
    change α * v a + β * v b ≤ v (α • a + β • b) at hmid
    change α * s + β * t < v (α • a + β • b)
    apply lt_of_lt_of_le _ hmid
    rcases hα.eq_or_lt with e|ha
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hs.le hα)
        (mul_lt_mul_of_pos_left ht (by linarith))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs ha)
        (mul_le_mul_of_nonneg_left ht.le hβ)
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc'
    (isOpen_lt continuous_snd (hv.comp continuous_fst)) (x := (x,v x)) (by simp)
  let g := f.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let c := f (0,1)
  have hfg (y : X) (t : ℝ) : f (y,t) = g y + c*t := by
    rw [show (y,t) = (y,(0:ℝ)) + t • ((0:X),(1:ℝ)) by simp,map_add,map_smul,
      smul_eq_mul,mul_comm t]
    rfl
  have hcpos : 0 < c := by
    have h1 := hf (x,v x-1) (show v x-1 < v x by linarith)
    rw [hfg,hfg] at h1
    linarith
  refine ⟨(-c⁻¹) • g, fun y => ?_⟩
  have hle : g y + c * v y ≤ g x + c * v x := by
    have ht : Tendsto (fun t => g y + c*t) (𝓝[<] (v y)) (𝓝 (g y + c*v y)) :=
      (continuous_const.add (continuous_const.mul continuous_id')).continuousAt.continuousWithinAt
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hfg,← hfg]
    exact (hf (y,t) ht).le
  rw [smul_apply, smul_eq_mul,map_sub]
  field_simp
  linarith

theorem upper_support {u : X → ℝ} {C : ℝ} (hu : Continuous u)
    (hsemi : ∀ x h, u (x+h)+u (x-h)-2*u x ≤ C*‖h‖^2) {A : ℝ} (hA : 0 ≤ A)
    (hc : C ≤ 2*A) :
    ∃ g : X → L, ∀ x y, u y - A*Q y ≤ u x - A*Q x + g x (y-x) := by
  let v := fun x => u x - A * Q x
  have hv : Continuous v := hu.sub (continuous_const.mul Q_smooth.continuous)
  have h (x d : X) : v (x+d) + v (x-d) ≤ 2*v x := by
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖d‖)
    have h2 := mul_le_mul_of_nonneg_left (Q_ge d) (show 0 ≤ 2*A by positivity)
    have h3 := congrArg (fun t => A*t) (Q_second x d)
    unfold v
    linarith [hsemi x d]
  exact Classical.axiomOfChoice (support hv h)

end Hessian.Verified.Peano
