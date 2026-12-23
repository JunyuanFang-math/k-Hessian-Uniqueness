import Hessian.LocalGrowth

/-! Lemma 3.2 on the open ball. The nonnegative outer integrals may be infinite.
Apply the local estimate at a smaller radius, enlarge its three integrals to
the given ball, and take the left limit in the remaining coefficient. -/

open MeasureTheory Filter Topology Metric Set Matrix
open scoped ENNReal
noncomputable section
namespace Hessian.Growth
variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

/-- Integral of a nonnegative density, including the value +∞. -/
def ballMass (f : X → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : X) s, ENNReal.ofReal (f x)

theorem ballMass_eq {f : X → ℝ} {s : ℝ}
    (hi : IntegrableOn f (ball (0 : X) s) volume)
    (hp : ∀ x ∈ ball (0 : X) s, 0 ≤ f x) :
    ballMass f s = ENNReal.ofReal (∫ x in ball (0 : X) s, f x) :=
  (ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_ball).mono hp)).symm

private theorem to_outer {f : X → ℝ} {s R : ℝ} (hs : s ≤ R)
    (hp : ∀ x ∈ ball (0 : X) R, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in ball (0 : X) s, f x) ≤ ballMass f R := by
  by_cases hi : IntegrableOn f (ball (0 : X) s) volume
  · rw [← ballMass_eq hi (fun x hx => hp x (ball_subset_ball hs hx))]
    exact lintegral_mono_set (ball_subset_ball hs)
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

private theorem expand_rhs {a b c s d r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (hd : 0 < d) (hr : 0 < r) :
    ENNReal.ofReal ((r/s)^d * a + d*b + d*s*c) =
      ENNReal.ofReal ((r/s)^d) * ENNReal.ofReal a + ENNReal.ofReal d * ENNReal.ofReal b +
        ENNReal.ofReal (d*s) * ENNReal.ofReal c := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hd.le,
    ENNReal.ofReal_mul (mul_nonneg hd.le hs.le)]

variable [DecidableEq ι] [Nonempty ι] {B : ι → ι → EuclideanSpace ℝ ι → ℝ}
    {e : EuclideanSpace ℝ ι → ℝ} {r R d : ℝ}

omit [Nonempty ι] [DecidableEq ι] in
private theorem trace_integrable
    (hB : ∀ i j, ContDiffOn ℝ 1 (B i j) (ball (0 : X) R)) (hrR : r < R) :
    IntegrableOn (trace B) (ball (0 : X) r) volume := by
  have ht : ContinuousOn (trace B) (closedBall (0 : X) r) :=
    continuousOn_finsetSum _ fun i _ => (hB i i).continuousOn.mono (closedBall_subset_ball hrR)
  exact (ht.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

/-- Lemma 3.2 with the matrix inequality in positive semidefinite order.
No regularity at the outer boundary and no global integrability are required. -/
theorem matrix_growth_open
    (hB : ∀ i j, ContDiffOn ℝ 1 (B i j) (ball (0 : X) R))
    (he : ContinuousOn e (ball (0 : X) R))
    (hpos : ∀ x ∈ ball (0 : X) R, (Matrix.of (fun i j => B i j x)).PosSemidef)
    (he0 : ∀ x ∈ ball (0 : X) R, 0 ≤ e x)
    (hmat : ∀ x ∈ ball (0 : X) R, ((trace B x / d + e x) • (1 : Matrix ι ι ℝ) -
      Matrix.of (fun i j => B i j x)).PosSemidef)
    (hd : 0 < d) (hr : 0 < r) (hrR : r < R) :
    ballMass (trace B) r ≤ ENNReal.ofReal ((r/R)^d) * ballMass (trace B) R +
      ENNReal.ofReal d * ballMass e R + ENNReal.ofReal (d*R) * ballMass (divNorm B) R := by
  have hR := hr.trans hrR
  have ht : ∀ x ∈ ball (0 : X) R, 0 ≤ trace B x :=
    fun x hx => (hpos x hx).trace_nonneg
  have hdiv : ∀ x ∈ ball (0 : X) R, 0 ≤ divNorm B x := fun _ _ => norm_nonneg _
  have hlim : Tendsto (fun s : ℝ => (r/s)^d) (𝓝[<] R) (𝓝 ((r/R)^d)) :=
    (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hR.ne').rpow_const
      (Or.inr hd.le)
  have hcoef := ENNReal.Tendsto.mul_const (b := ballMass (trace B) R)
    (ENNReal.tendsto_ofReal hlim)
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hr hR) d)).ne')
  apply ge_of_tendsto ((hcoef.add_const (ENNReal.ofReal d * ballMass e R)).add_const
    (ENNReal.ofReal (d*R) * ballMass (divNorm B) R))
  filter_upwards [Ioo_mem_nhdsLT hrR] with s hs
  have hs0 := hr.trans hs.1
  have hb : ball (0 : X) s ⊆ ball 0 R := ball_subset_ball hs.2.le
  have hc : closedBall (0 : X) s ⊆ ball 0 R := closedBall_subset_ball hs.2
  have hloc := matrix_growth_local isOpen_ball hc hB (he.mono hc)
    (fun x hx => hpos x (hb hx)) (fun x hx => he0 x (hc hx)) (by
      intro x hx w hw
      have hw' := (hmat x (hb hx)).dotProduct_mulVec_nonneg w
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, hw, smul_eq_mul, mul_one] at hw'
      exact sub_nonneg.mp hw') hd hr hs.1
  rw [ballMass_eq (trace_integrable hB hrR) (fun x hx => ht x (ball_subset_ball hrR.le hx))]
  apply (ENNReal.ofReal_le_ofReal hloc).trans
  rw [expand_rhs (setIntegral_nonneg measurableSet_ball (fun x hx => ht x (hb hx)))
    (setIntegral_nonneg measurableSet_ball (fun x hx => he0 x (hb hx)))
    (setIntegral_nonneg measurableSet_ball (fun x hx => hdiv x (hb hx))) hs0 hd hr]
  exact add_le_add (add_le_add
    (mul_le_mul' le_rfl (to_outer hs.2.le ht))
    (mul_le_mul' le_rfl (to_outer hs.2.le he0)))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.2.le hd.le))
      (to_outer hs.2.le hdiv))

/-- The real-valued version of (3.4) when all outer terms are integrable. -/
theorem matrix_growth_open_real
    (hB : ∀ i j, ContDiffOn ℝ 1 (B i j) (ball (0 : X) R))
    (he : ContinuousOn e (ball (0 : X) R))
    (hpos : ∀ x ∈ ball (0 : X) R, (Matrix.of (fun i j => B i j x)).PosSemidef)
    (he0 : ∀ x ∈ ball (0 : X) R, 0 ≤ e x)
    (hmat : ∀ x ∈ ball (0 : X) R, ((trace B x / d + e x) • (1 : Matrix ι ι ℝ) -
      Matrix.of (fun i j => B i j x)).PosSemidef)
    (hd : 0 < d) (hr : 0 < r) (hrR : r < R)
    (iB : IntegrableOn (trace B) (ball (0 : X) R) volume)
    (ie : IntegrableOn e (ball (0 : X) R) volume)
    (idiv : IntegrableOn (divNorm B) (ball (0 : X) R) volume) :
    (∫ x in ball (0 : X) r, trace B x) ≤ (r/R)^d * (∫ x in ball (0 : X) R, trace B x) +
      d * (∫ x in ball (0 : X) R, e x) + d * R * (∫ x in ball (0 : X) R, divNorm B x) := by
  have hR := hr.trans hrR
  have ht : ∀ x ∈ ball (0 : X) R, 0 ≤ trace B x :=
    fun x hx => (hpos x hx).trace_nonneg
  have hdiv : ∀ x ∈ ball (0 : X) R, 0 ≤ divNorm B x := fun _ _ => norm_nonneg _
  have ht0 := setIntegral_nonneg (μ := volume) measurableSet_ball ht
  have he' := setIntegral_nonneg (μ := volume) measurableSet_ball he0
  have hd' := setIntegral_nonneg (μ := volume) measurableSet_ball hdiv
  have h := matrix_growth_open hB he hpos he0 hmat hd hr hrR
  rw [ballMass_eq (trace_integrable hB hrR) (fun x hx => ht x (ball_subset_ball hrR.le hx)),
    ballMass_eq iB ht, ballMass_eq ie he0, ballMass_eq idiv hdiv,
    ← expand_rhs ht0 he' hd' hR hd hr] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end Hessian.Growth

