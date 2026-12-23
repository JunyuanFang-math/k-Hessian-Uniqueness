import Hessian.RegUpper
import Hessian.RegKernel
import Hessian.EstPhi

/-! A single decreasing sequence on the entire space. We use the same
radial kernel and the same radii for both functions in (3.5). -/
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff
noncomputable section
namespace Hessian.Reg

variable {n k : ℕ}
local notation "X" => TW2.Space n
local notation "Ω" => (Set.univ : Set (Point n))
variable {u : FieldOn (Set.univ : Set (Point n))} {f : TW2.Space n → ℝ}

/-- Normalize the weight once in dimension n. -/
def radial (r : ℝ) (f : TW2.Space n → ℝ) (m : ℕ) (x : TW2.Space n) :=
  (mass n r)⁻¹ * TW2.meanAt r f x (stepSize m)

theorem radial_limit (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ y ∂volume, u (whole n y) = (f y : EReal))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hm : 0 < mass n r) (x : X) :
    Tendsto (fun m => (radial r f m x : EReal)) atTop (𝓝 (u (whole n x))) := by
  have hi := integrable hk hu hf
  have hs : Tendsto stepSize atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall stepSize_pos⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := EReal.coe_toReal (hu.noTop (whole n x)) (ne_bot_of_gt ha)
    refine Eventually.of_forall fun m => ha.trans_le ?_
    have hl := mean_lower hk hkn hu hf hi hr hr1 x he.symm (stepSize_pos m)
    exact he.symm.le.trans (EReal.coe_le_coe_iff.mpr ((le_inv_mul_iff₀ hm).mpr hl))
  · intro a ha
    obtain ⟨b, hb, hba⟩ := EReal.exists_between_coe_real ha
    filter_upwards [hs.eventually (mean_upper hu hf hi hm x hb)] with m h
    exact (EReal.coe_lt_coe_iff.mpr h).trans hba

/-- The approximations are smooth on the whole space. The order and the
limit hold at every center, including those at which the limit is −∞. -/
theorem radial_approximation (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u (whole n x) = (f x : EReal)) (hn : ∀ᵐ x ∂volume, f x < 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hm : 0 < mass n r) :
    (∀ m, ContDiff ℝ ∞ (radial r f m) ∧ (∀ x, radial r f m x < 0) ∧
      ∀ x, TW2.Cone k (TW2.hess (radial r f m) x)) ∧ Antitone (radial r f) ∧
      ∀ x, Tendsto (fun m => (radial r f m x : EReal)) atTop (𝓝 (u (whole n x))) := by
  have hi := integrable hk hu hf
  refine ⟨?_, ?_, radial_limit hk hkn hu hf hr hr1 hm⟩
  · intro m
    obtain ⟨hs,hc⟩ := radial_smooth_cone hk hkn hu (nonpos hk hu hf hn) hf hr hr1
      (stepSize_pos m) (inv_pos.mpr hm)
    exact ⟨hs, fun x => mul_neg_of_pos_of_neg (inv_pos.mpr hm)
      (mean_neg hi hn hm x (stepSize_pos m)), hc⟩
  · intro i j hij x
    exact mul_le_mul_of_nonneg_left (mean_mono hk hkn hu hf hi hr hr1 x (stepSize_pos j)
      (stepSize_anti hij)) (inv_pos.mpr hm).le

/-- The real representative used to perform the convolution can be assigned
an arbitrary value at poles. Here we use EReal.toReal. -/
def realPart (u : FieldOn (Set.univ : Set (Point n))) (x : TW2.Space n) :=
  (u (whole n x)).toReal

theorem realPart_ae (hk : 1 ≤ k) (hu : Phi k u) :
    ∀ᵐ x ∂volume, u (whole n x) = (realPart u x : EReal) := by
  have hfin := (Approx.local_integrability hk isOpen_univ hu).1
  filter_upwards [(whole_volume n).quasiMeasurePreserving.ae hfin] with x hx
  exact (EReal.coe_toReal (hu.noTop _) hx).symm

/-- The statement before (3.5) for all strictly negative whole-space inputs
in the manuscript's class. One radius parameter works for all such inputs. -/
theorem whole_approximation (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < mass n r ∧
    ∀ u : FieldOn Ω, PaperPhi k u → (∀ x, u x < 0) →
      (∀ m, ContDiff ℝ ∞ (radial r (realPart u) m) ∧
        (∀ x, radial r (realPart u) m x < 0) ∧
        ∀ x, TW2.Cone k (TW2.hess (radial r (realPart u) m) x)) ∧
      Antitone (radial r (realPart u)) ∧
      ∀ x, Tendsto (fun m => (radial r (realPart u) m x : EReal)) atTop
        (𝓝 (u (whole n x))) := by
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight n
  refine ⟨r,hr,hr1,hm,?_⟩
  intro v hv hn
  have hv' := (paperPhi_iff hk hkn isOpen_univ).mp hv
  have he := realPart_ae hk hv'
  refine radial_approximation hk hkn hv' he ?_ hr hr1 hm
  filter_upwards [he] with x hx
  exact EReal.coe_lt_coe_iff.mp (by rw [← hx, EReal.coe_zero]; exact hn _)

end Hessian.Reg
