import ExistLocalDef
import ExistLocalLimit

/-! Local Dirichlet problems with continuous boundary values and a smooth
nonnegative density. The only solvability input concerns smooth boundary
values and a strictly positive smooth density. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω D : Set (Point n)}

namespace LocalDirichlet

theorem approximate_trace (ho : IsOpen Ω) (R : Set Ω) (hr : IsOpen R)
    (hc : IsCompact (closure R)) (w : Ω → ℝ) (hw : Continuous w) (i : ℕ) :
    ∃ g : Point n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ y : patch R, |g y.val - w (inc R y)| ≤ stepSize i := by
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp (Mollification.uniform ho E hw hc)
    _ (stepSize_pos i)).exists
  refine ⟨_,smooth_reg ho E hw j,?_⟩
  intro y
  have hy : inc R y ∈ range (inc R) := mem_range_self _
  rw [range_inc,hr.interior_eq] at hy
  have h := hj _ (subset_closure hy)
  rw [dist_comm, Real.dist_eq] at h
  exact h.le

theorem quadratic (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) :
    ∃ (q : D → ℝ) (c : ℝ), 0 < c ∧ Phi k (liftField q) ∧
      (∀ x, q x ∈ Icc (-2 : ℝ) (-1)) ∧
      hessianMeasure k (liftField q) = ENNReal.ofReal c • dx D := by
  obtain ⟨R,hR⟩ := hb.isCompact_closure.bddAbove_image Quadratic.smooth_sq.continuous.continuousOn
  let a := (|R| + 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  refine ⟨fun x => Quadratic.q a (-2) x.val, (2*a)^k * (n.choose k : ℝ), by positivity,
    Quadratic.admissible ho ha.le _, ?_,
    Quadratic.measure_eq ho (hessian_graph hk hkn ho) ha.le _⟩
  intro x
  have hx : Quadratic.normSq x.val ≤ R := hR ⟨x.val,subset_closure x.property,rfl⟩
  have hu : a * Quadratic.normSq x.val ≤ 1 := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < |R| + 1)).mpr (by linarith [le_abs_self R])
  unfold Quadratic.q
  exact ⟨le_add_of_nonneg_left (mul_nonneg ha.le
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)),by linarith⟩

theorem density (f : Point n → ℝ) (hp : ∀ z, 0 ≤ f z) {c : ℝ}
    (hc : 0 < c) (i : ℕ) :
    (dx D).withDensity (fun x => ENNReal.ofReal (f x.val + stepSize i ^ k * c)) =
    (dx D).withDensity (fun x => ENNReal.ofReal (f x.val)) +
      ENNReal.ofReal (stepSize i) ^ k • (ENNReal.ofReal c • dx D) := by
  have hi := stepSize_pos i
  rw [smul_smul, ← withDensity_const, ← withDensity_add_right _ measurable_const]
  congr 1
  funext x
  rw [Pi.add_apply, ENNReal.ofReal_add (hp _) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hi.le]

end LocalDirichlet
open LocalDirichlet

/-- Approximate the trace uniformly on the compact closure and add the
density of a small quadratic to make the right hand side strictly positive.
Comparison gives uniform convergence up to the boundary. -/
theorem continuous_trace (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (R : Set Ω) (hr : IsOpen R) (hc : IsCompact (closure R))
    (hpos : PositiveDirichlet k (patch R)) (f : Point n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z, 0 ≤ f z) (w : Ω → ℝ) (hw : Continuous w) :
    ∃ p : patch R → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = (dx (patch R)).withDensity
        (fun x => ENNReal.ofReal (f x.val)) ∧
      Tendsto (fun y => p y - w (inc R y)) (cocompact (patch R)) (𝓝 0) := by
  have hD := Restriction.isOpen ho.1 R
  have hb := ho.2.2.2.1.subset (patch_subset R)
  obtain ⟨q,c,hc',hq,hrq,hqm⟩ := quadratic hk hkn hD hb
  choose g hg herr using approximate_trace ho.1 R hr hc w hw
  let μ := (dx (patch R)).withDensity (fun x => ENNReal.ofReal (f x.val))
  have hs (i : ℕ) : ∃ u : patch R → ℝ, Continuous u ∧ Phi k (liftField u) ∧
      hessianMeasure k (liftField u) =
        μ + ENNReal.ofReal (stepSize i) ^ k • hessianMeasure k (liftField q) ∧
      Tendsto (fun x => u x - g i x.val) (cocompact (patch R)) (𝓝 0) := by
    have hi := stepSize_pos i
    unfold μ
    rw [hqm,← density f hp hc' i]
    exact hpos (fun z => f z + stepSize i ^ k * c) (g i) (hf.add contDiff_const) (hg i)
      (fun z => add_pos_of_nonneg_of_pos (hp z) (by positivity))
  choose u hu hp' hm ht using hs
  have hu' := LocalDirichlet.bound hk hkn hD hb hq hrq hp' hm
    (g := fun i x => g i x.val) (w := w ∘ inc R) ht herr
  obtain ⟨p,hpc,hun,he,hpt⟩ := LocalDirichlet.limit hu hu'
    (g := fun i x => g i x.val) (w := w ∘ inc R) ht herr
  have hpp := uniform_phi hk hkn hD hu hp' hun
  exact ⟨p,hpc,hpp,measure_limit hk hkn hD hq hp' hm hpp he,hpt⟩

end Hessian.Verified
