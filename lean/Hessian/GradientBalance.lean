import Hessian.GradientProduct
open TW2 Set Metric Matrix
noncomputable section
namespace Hessian.Gradient
open MatrixPart
variable {n k : ℕ} {x : Space n} {r M b s t u : ℝ}

theorem cross (hk : 2 ≤ k) (hkn : k ≤ n) {A : Hessian.Mat n} (ha : Cone k A)
    (f g : FieldFn n) {a c d : ℝ} (ha' : 0 ≤ a) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hf : ∀ i, a*|dir (basisVec i) f x| ≤ c)
    (hg : ∀ i, |dir (basisVec i) g x| ≤ d) :
    |a * pairing (k-1) A f g x| ≤ (n:ℝ)^3 * minors (k-1) A * (c*d) := by
  have hn := ha.2 (k-1) (by omega) (by omega)
  simp only [pairing, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, (n:ℝ)*minors (k-1) A * (c*d) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,abs_of_nonneg ha',abs_mul,abs_mul,mul_left_comm,← mul_assoc a]
      exact mul_le_mul (tensor_entry_le hkn (by omega) ha i l)
        (mul_le_mul (hf i) (hg l) (abs_nonneg _) hc) (by positivity) (by positivity)
    _ = _ := by simp; ring

theorem symm_pair {A : Hessian.Mat n} (hA : Cone k A) (hkn : k ≤ n)
    (hk : 2 ≤ k) (f g : FieldFn n) (x : Space n) :
    pairing (k-1) A f g x = pairing (k-1) A g f x := by
  have h := (isHermitian_iff_isSymm.mp (tensor_psd hkn
    (by omega : k-1 < k) hA).isHermitian)
  unfold pairing
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [h.apply, mul_comm (dir _ f _)]

theorem station_bound (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hbu : b*u ≤ 6*r*s)
    {w y z : ℝ} (hw : |w| ≤ 2*r) (hy : |y| ≤ s)
    (he : w*s^2 + t*z + 2*b*u*y = 0) : t * |z| ≤ 14*r*s^2 := by
  rw [← abs_of_nonneg ht,← abs_mul,show t*z = -(w*s^2+2*b*u*y) by linarith,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg s),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b*u)]
  have hl := mul_le_mul_of_nonneg_right hw (sq_nonneg s)
  have h₂ := mul_le_mul hbu hy (abs_nonneg _) (by positivity)
  linarith

theorem balance (hr : 0 < r) (hs : 0 < s) (hm : 0 < M) (ht : 0 ≤ t) (ht' : t ≤ r^2)
    (hb : b*M = 2*r*s) (hb' : 0 < b) {N P X Y Z : ℝ} (hN : 0 ≤ N) (hp : 0 < P)
    (hx : |X| ≤ 2*N*P) (hy : |t*Y| ≤ N*P*(14*r*s^2*(2*r)))
    (hz : P*s^2 ≤ Z) (h : s^2 * X + Y + Y + 2*b*Z ≤ 0) :
    t*s ≤ 15*N*r*M := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (by positivity : 0 ≤ t*s^2)
  have h2 := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ s^2*2*N*P)
  have h3 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ t*2*b)
  have h4 := mul_le_mul_of_nonneg_left h ht
  have h5 : 2*b*P*s^2*t ≤ 58*N*P*r^2*s^2 := by
    linarith only [h1,h2,h3,h4,(abs_le.mp hy).1]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*P*r*s^2)
  have h6 := mul_le_mul_of_nonneg_right h5 hm.le
  have h7 := congrArg (fun z => 2*z*P*s^2*t) hb
  linarith only [h6,h7, show 0 ≤ N*P*r^2*s^2*M by positivity]

end Hessian.Gradient
