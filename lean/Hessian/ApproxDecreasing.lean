import Hessian.ApproxCone
import Hessian.ApproxLower
import Hessian.ApproxUpper
import Hessian.ApproxSelect

/-! Decreasing approximation on a fixed compact subset. At each cutoff
radius we choose the heat parameter small enough to control both the
lost mass and the comparison error. A small vertical translation then
puts the approximation strictly above the representative. Compactness
permits one decreasing subsequence on the entire set. -/

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Hessian.TW2
open Hessian.Approx Hessian.Mollification

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

/-- Local smooth approximation from above, also at points with value minus
infinity. The approximating functions are smooth on the entire coordinate
space. The cone constraint and the order are local to the compact set. -/
theorem decreasing_approximation (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) (K : Set Ω) (hK : IsCompact K) :
    ∃ v : ℕ → Point n → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, ∀ x ∈ K, closedCone k (hessian (v i) x.val)) ∧
      (∀ x ∈ K, Antitone fun i => v i x.val) ∧
      ∀ x ∈ K, Tendsto (fun i => (↑(v i x.val) : EReal)) atTop (𝓝 (u x)) := by
  obtain ⟨hfin,hint⟩ := local_integrability hk hΩ hu
  have him := hK.image continuous_subtype_val
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between him hΩ (Subtype.coe_image_subset _ _)
  let U := interior L
  have ho : IsOpen U := isOpen_interior
  have hl : IsCompact (closure U) := hL.closure_of_subset interior_subset
  have hi : closure U ⊆ Ω := (closure_minimal interior_subset hL.isClosed).trans hLΩ
  have hU : U ⊆ Ω := subset_closure.trans hi
  obtain ⟨P,hP,hUP,hPΩ⟩ := exists_compact_between hl hΩ hi
  obtain ⟨C,hub⟩ := compact_upper hu hP hPΩ
  let g := fun y => (gap u C hU y).toReal
  obtain ⟨hg,hgf⟩ := gap_integrable hΩ hu hfin hint ho hl hi hU C
  obtain ⟨δ,hδ,hδU⟩ := him.exists_thickening_subset_open ho hKL
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((shrink (n := n)).eventually_lt_const hδ)
  let j := fun i : ℕ => i + N
  let e := fun i : ℕ => 1 / ((i:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoice (i : ℕ) : ∃ s : ℝ, 0 < s ∧ dist (∫ z, cutoff n (j i) s z) 1 < e i ∧
      ∀ x ∈ K, u x < ↑(C + e i - (cutoff n (j i) s ⋆[lsmul ℝ ℝ, volume] g) x.val) := by
    have hei : 0 < e i := by unfold e; positivity
    have ha := cutoff_above hk hΩ hu hP hPΩ hub hU ho hl hUP hg hgf hei
    obtain ⟨s,⟨hs,hm⟩,ha'⟩ := ((eventually_mem_nhdsWithin.and
      (Metric.tendsto_nhds.mp (cutoff_mass n (j i)) _ hei)).and ha).exists
    refine ⟨s,hs,hm,fun x hx => ha' _ x ?_⟩
    exact interior_subset (hUP (subset_closure (hKL ⟨x,hx,rfl⟩)))
  choose s hs hm ha using hchoice
  let ψ := fun i => cutoff n (j i) (s i)
  have hsm (i) : ContDiff ℝ ∞ (ψ i) := cutoff_smooth _ _ _
  have hcc (i) : HasCompactSupport (ψ i) := cutoff_compact _ _ _
  have hn (i) : ∀ z, 0 ≤ ψ i z := cutoff_nonneg _ _ (hs i)
  have hsupp (r : ℝ) (hr : 0 < r) : ∀ᶠ i in atTop, Function.support (ψ i) ⊆ ball 0 r := by
    filter_upwards [((shrink (n := n)).comp (tendsto_add_atTop_nat N)).eventually_lt_const hr]
      with i hi'
    exact (cutoff_support n (j i) (s i)).trans (ball_subset_ball hi'.le)
  have hm' : Tendsto (fun i => ∫ z, ψ i z) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds he (fun _ => dist_nonneg) (fun i => (hm i).le))
  let v := fun i (x : Point n) => C + e i - (ψ i ⋆[lsmul ℝ ℝ, volume] g) x
  have hv (i) : ContDiff ℝ ∞ (v i) :=
    contDiff_const.sub ((hcc i).contDiff_convolution_left _ (hsm i) hg.locallyIntegrable)
  have hupp (x : Ω) (hx : x ∈ K) (b : ℝ) (hb : u x < ↑b) :
      ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ W ∩ K, v i y.val < b := by
    obtain ⟨W,hW,hw⟩ := upper_limit hΩ hu hU ho C hg hgf (fun i => (hsm i).continuous)
      hcc hn hsupp hm' he x (hKL ⟨x,hx,rfl⟩) b hb
    exact ⟨W,hW,hw.mono fun _ h y hy => h y hy.1⟩
  obtain ⟨φ,_,hdec,hlim⟩ := select_decreasing hu hK (fun i => (hv i).continuous) ha hupp
  refine ⟨v ∘ φ,fun i => hv (φ i),?_,hdec,hlim⟩
  intro m x hx
  let i := φ m
  have hid : hessian (v i) x.val = -hessian (ψ i ⋆[lsmul ℝ ℝ, volume] g) x.val :=
    hessian_const_sub (C := C + e i) (EventuallyEq.refl _ _)
  change closedCone k (hessian (v i) x.val)
  rw [hid]
  refine gap_cone hk hkn hΩ hu hfin hint U hU ho hl hi hP hUP hPΩ hub (ψ i)
    ((hsm i).of_le (by simp)) (hcc i) (hn i) x.val ?_
  intro y hy
  have hh := cutoff_support n (j i) (s i) (show x.val-y ∈ Function.support (ψ i) from hy)
  rw [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hh
  exact hδU (mem_thickening_iff.mpr ⟨x.val,⟨x,hx,rfl⟩,hh.trans (hN (j i) (Nat.le_add_left _ _))⟩)

end Hessian.TW2
