import Hessian.LipRoof
import Hessian.UnitBounds

open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

open scoped NNReal

omit [DecidableEq ι] in
theorem chi_bounds {R : ℝ} (hr : 0 < R) {x : Y} (hx : x ∈ ball 0 R) :
    0 < chi R x ∧ chi R x ≤ 1 := by
  rw [mem_ball,dist_zero_right] at hx
  unfold chi
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith [norm_nonneg x])),
    sub_le_self _ (by positivity)⟩

omit [DecidableEq ι] in
theorem roof_ge {R : ℝ} (hr : 0 < R) (M J : ℝ) {h : Y → ℝ} (hh : Continuous h)
    (x : Y) (hx : x ∈ ball 0 R) : h x ≤ roof R M J h x := by
  have hy : x ∈ closedBall (0 : Y) (2*R) :=
    ball_subset_closedBall (ball_subset_ball (by linarith : R ≤ 2*R) hx)
  simpa [cost] using le_roof R M J hh x x hy

set_option maxHeartbeats 600000 in
omit [DecidableEq ι] in
theorem roof_continuous {R : ℝ} (hr : 0 < R) (M J : ℝ) {h : Y → ℝ} (hh : Continuous h) :
    ContinuousOn (roof R M J h) (ball 0 R) := by
  let g := fun x y => h y - cost R M J x (dist y x)
  let T := closedBall (0 : Y) (2*R)
  have ci : ContinuousOn (Function.uncurry g) (ball 0 R ×ˢ T) := by
    intro p hp
    have hn := (chi_bounds hr hp.1).1.ne'
    have ch : ContinuousAt (fun t : Y × Y => chi R t.1) p := by unfold chi; fun_prop
    have wc : ContinuousAt (fun t : Y × Y => weight R M t.1) p :=
      (continuousAt_const (y := M/R)).div (ch.pow (N+2)) (pow_ne_zero (N+2) hn)
    have bc : ContinuousAt (fun t : Y × Y => bend R M J t.1) p :=
      ((continuousAt_const (y := J)).mul wc).div ((continuousAt_const (y := R)).mul ch) (mul_ne_zero hr.ne' hn)
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun t : Y × Y => h t.2 - cost R M J t.1 (dist t.2 t.1)) p
    have dc : ContinuousAt (fun t : Y × Y => dist t.2 t.1) p := by fun_prop
    exact (hh.comp continuous_snd).continuousAt.sub
      (((wc.mul dc).div_const 2).sup ((wc.mul dc).sub (bc.mul (dc.pow 2))))

  have h0 : (0:Y) ∈ T := mem_closedBall_self (by positivity)
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hs,hs'⟩ := (isCompact_closedBall (0:Y) (2*R)).mem_uniformity_of_prod
    (f := g) ci hx (dist_mem_uniformity he)
  filter_upwards [hs] with y hy
  obtain ⟨a,ha,_,hea⟩ := roof_max R M J hh x 0 h0
  obtain ⟨b,hb,_,heb⟩ := roof_max R M J hh y 0 h0
  have hdiff (z : Y) (hz : z ∈ T) : |g y z - g x z| < ε := by
    rw [← Real.dist_eq]
    exact hs' y hy z hz
  have h1 : g y a ≤ roof R M J h y := le_roof R M J hh y a ha
  have h2 : g x b ≤ roof R M J h x := le_roof R M J hh x b hb
  change roof R M J h x = g x a at hea
  change roof R M J h y = g y b at heb
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_lt.mp (hdiff a ha)).1,(abs_lt.mp (hdiff b hb)).2]

open scoped Classical

omit [DecidableEq ι] in
def cover (R M J : ℝ) (h : Y → ℝ) (x : Y) :=
  if x ∈ ball (0 : Y) R then roof R M J h x else h x

omit [DecidableEq ι] in
theorem cover_trace (R M J : ℝ) (h : Y → ℝ) (x : Y) (hx : x ∈ sphere 0 R) :
    cover R M J h x = h x := by
  simp [cover,mem_ball,mem_sphere.mp hx]

omit [DecidableEq ι] in
theorem cover_continuous {R M : ℝ} (hr : 0 < R) (hm : 0 < M) (J : ℝ)
    {h : Y → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContinuousOn (cover R M J h) (closedBall 0 R) := by
  intro x hx
  rcases (mem_closedBall.mp hx).lt_or_eq with hi|hi
  · have hxb := mem_ball.mpr hi
    apply ContinuousAt.continuousWithinAt
    apply ((roof_continuous hr M J hh.continuous).continuousAt (isOpen_ball.mem_nhds hxb)).congr
    filter_upwards [isOpen_ball.mem_nhds hxb] with z hz
    simp [cover,hz]
  obtain ⟨D,hD⟩ := hh.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Y) (2*R)) (isCompact_closedBall 0 (2*R))
  have hz : chi R x = 0 := by
    rw [chi,← dist_zero_right,hi,div_self (by positivity),sub_self]
  have hc : Continuous (fun z : Y => 2 * (D:ℝ) * chi R z ^ (N+2)) := by
    unfold chi; fun_prop
  have ht : ∀ᶠ z in 𝓝 x, 2 * (D:ℝ) * chi R z ^ (N+2) < M / R :=
    hc.continuousAt.eventually_lt_const (by simp [hz]; positivity)
  apply ContinuousAt.continuousWithinAt
  apply hh.continuous.continuousAt.congr
  filter_upwards [ht] with z htz
  by_cases hzb : z ∈ ball (0 : Y) R
  · unfold cover
    simp only [hzb, ↓reduceIte]
    have hw : 2 * (D:ℝ) ≤ weight R M z :=
      (le_div_iff₀ (pow_pos (chi_bounds hr hzb).1 _)).mpr htz.le
    have hzc : z ∈ closedBall (0:Y) (2*R) :=
      ball_subset_closedBall (ball_subset_ball (by linarith : R ≤ 2*R) hzb)
    obtain ⟨y,hy,_,he⟩ := roof_max R M J hh.continuous z z hzc
    apply le_antisymm (roof_ge hr M J hh.continuous z hzb)
    rw [he]
    have hd := hD.dist_le_mul y hy z hzc
    rw [Real.dist_eq] at hd
    have hp : weight R M z * dist y z / 2 ≤ cost R M J z (dist y z) := le_max_left _ _
    linarith [le_abs_self (h y-h z),mul_le_mul_of_nonneg_right hw (dist_nonneg (x := y) (y := z))]
  · simp [cover,hzb]

end Hessian.Reg.Perron
