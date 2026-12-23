import Hessian.SigmaTube
import Hessian.StableLine
import Hessian.RootPath
import Hessian.MixedCone

/-! Hyperbolicity in every direction of the open Hessian cone.
Starting with the identity direction, vary the real part of the matrix
along a line. No root crosses the real axis. -/
open Matrix Filter Topology Hessian.MatrixPart
noncomputable section
namespace Hessian.Stable
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S]
    {c : S → ℝ} {L : S → Matrix ι ι ℝ →ₗ[ℝ] ℝ} {d : ℕ}
local notation "M" => Matrix ι ι ℝ

theorem inward {B : M} (hb : cone d B) :
    ∃ t : ℝ, 0 < t ∧ cone d (B - t • 1) := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l ∈ Finset.range (d+1),
      0 < MatrixPart.sigma (B - t • 1) l := by
    apply (Finset.eventually_all _).mpr
    intro l hl
    have hp := hb.2 l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    have hc : Continuous (fun t : ℝ => MatrixPart.sigma (B - t • 1) l) :=
      (continuous_sigma l).comp (continuous_const.sub (continuous_id.smul continuous_const))
    exact (hc.continuousAt (x := 0)).continuousWithinAt.eventually
      (lt_mem_nhds (by simpa using hp))
  obtain ⟨t,ht',ht⟩ := (hh.and (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)).exists
  exact ⟨t,ht,by rw [transpose_sub,transpose_smul,transpose_one,hb.1],
    fun i hi => ht' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

variable (hd : d ≤ Fintype.card ι) (rep : ∀ A : Matrix ι ι ℝ, MatrixPart.sigma A d =
    ∑ s, c s * (L s A)^d)
include hd rep

theorem along {A B : M} (ha : Aᵀ = A) (hb : cone d B) (z : ℂ) (hz : 0 ≤ z.im) :
    (∑ s, (c s : ℂ) * ((L s A : ℂ) + Complex.I * L s 1 + z * L s B)^d) ≠ 0 := by
  let u := fun (t : ℝ) s => (t : ℂ) * L s A + Complex.I * L s 1
  let v := fun s => L s B
  let p := fun t => line c (u t) v d
  have hp : 0 < ∑ s, c s * v s ^ d := (rep B) ▸ hb.2 d le_rfl
  have hg := fun t => degree_line c (u t) v d hp
  have hn : ∀ t (w : ℂ), w.im = 0 → (p t).eval w ≠ 0 := by
    intro t w hw
    have hs : (t • A + w.re • B)ᵀ = t • A + w.re • B := by
      rw [transpose_add,transpose_smul,transpose_smul,ha,hb.1]
    have eq : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hw]
    have hh := Sigma.no_real (c := c) (L := L) hd rep hs
    unfold p
    rw [eval_line]
    apply ne_of_eq_of_ne _ hh
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [u,v,map_add,map_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,eq]
    ring
  have h0 : ∀ w : ℂ, 0 ≤ w.im → (p 0).eval w ≠ 0 := by
    intro w hw
    simpa [p,eval_line,u,v] using Sigma.start (c := c) (L := L) hd rep hb w hw
  have he : ∀ w : ℂ, Continuous (fun t => (p t).eval w) := by
    intro w
    simp only [p,eval_line,u]
    fun_prop
  have hr := RootPath.upper (p := p) (fun t => (hg t).1) (fun t => (hg t).2)
    (by exact_mod_cast hp.ne') he hn h0 z hz
  simpa [p,eval_line,u,v] using hr

theorem tube {A B : M} (ha : Aᵀ = A) (hb : cone d B) :
    (∑ s, (c s : ℂ) * ((L s A : ℂ) + Complex.I * L s B)^d) ≠ 0 := by
  obtain ⟨t,ht,ht'⟩ := inward hb
  have hs : (t⁻¹ • A)ᵀ = t⁻¹ • A := by rw [transpose_smul,ha]
  have hh := along (c := c) (L := L) hd rep hs ht' (Complex.I * (t⁻¹ : ℝ)) (by simp [ht.le])
  have he : (∑ s, (c s : ℂ) * ((L s (t⁻¹ • A) : ℂ) + Complex.I * L s 1 +
      Complex.I * (t⁻¹ : ℝ) * L s (B - t • 1))^d) =
      ((t : ℂ)⁻¹)^d * ∑ s, (c s : ℂ) * ((L s A : ℂ) + Complex.I * L s B)^d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm _ (c s : ℂ), ← mul_pow]
    congr 2
    simp only [map_sub,map_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_sub]
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  rw [he] at hh
  exact right_ne_zero_of_mul hh

end Hessian.Stable
