import Hessian.ApproxBound
import Hessian.Sigma

/-! A lower bound for the heat kernel on a small patch absorbs the
boundary error in the comparison estimate. The patch can be centered at
a pole, since we evaluate the comparison at a nearby finite point. -/
open MeasureTheory Filter Topology Set Metric Matrix
open scoped ENNReal
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

theorem identity_dual (hk : 1 ≤ k) (A : Mat n) (_ : A.IsSymm) (ha : closedCone k A) :
    0 ≤ ((1 : Mat n) * A).trace := by
  rw [one_mul, ← Sigma.sigma_one]
  exact ha 1 le_rfl hk

theorem heat_ge {B : Mat n} {f : Point n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) {s : ℝ} (hs : 0 < s)
    (x : Point n) {c : ℝ} (hh : ∀ y ∈ Function.support f, c ≤ ker B s (x-y)) :
    c * (∫ y, f y) ≤ heat B f s x := by
  rw [heat_swap B f hs, ← integral_const_mul]
  apply integral_mono ((hf.integrable_of_hasCompactSupport hc).const_mul c)
    ((((ker_cont B s).comp (continuous_const.sub continuous_id')).mul hf
      ).integrable_of_hasCompactSupport (hc.mul_left (f := fun y => ker B s (x-y))))
  intro y
  by_cases hy : f y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (hh y hy) (hn y)

private theorem nearby (x : Point n) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    {L : Set (Point n)} (hx : x ∈ interior L) :
    ∃ U : Set (Point n), IsOpen U ∧ x ∈ U ∧ U ⊆ L ∧
      ∀ z ∈ U, ∀ y ∈ U, 1/2 ≤ ker 1 s (z-y) := by
  let g := fun p : Point n × Point n => ker 1 s (p.1 - p.2)
  have hg : Continuous g := (ker_cont 1 s).comp (continuous_fst.sub continuous_snd)
  have h0 : 1 ≤ g (x,x) := by
    simp only [g,sub_self,ker,q,mulVec_zero,dotProduct_zero,neg_zero,zero_div,Real.exp_zero]
    exact (one_le_div₀ (pow_pos hs _)).mpr (pow_le_one₀ hs.le (by linarith))
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp
    ((hg.continuousAt (x := (x,x))).preimage_mem_nhds
      (Ioi_mem_nhds (show 1/2 < g (x,x) by linarith)))
  let U := interior ((V ∩ W) ∩ L)
  have hu : U ⊆ (V ∩ W) ∩ L := interior_subset
  refine ⟨U,isOpen_interior, mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem hV hW) (mem_interior_iff_mem_nhds.mp hx)),
    hu.trans inter_subset_right,fun z hz y hy => ?_⟩
  exact le_of_lt (show 1/2 < g (z,y) from hVW ⟨(hu hz).1.1,(hu hy).1.2⟩)

theorem local_integrability (hk : 1 ≤ k) (hΩ : IsOpen Ω) (hu : Phi k u) :
    (∀ᵐ x ∂dx Ω, u x ≠ ⊥) ∧
    (∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) := by
  apply integrable_of_gap hΩ hu
  intro x
  obtain ⟨K,hK,hx,hKΩ⟩ := exists_compact_subset hΩ x.property
  obtain ⟨L,hL,hxL,hLK⟩ := exists_compact_subset isOpen_interior hx
  obtain ⟨C,hub⟩ := compact_upper hu hK hKΩ
  obtain ⟨δ,hδ,hb⟩ := minorant_bound hΩ hu PosDef.one (identity_dual hk) hK hKΩ hub hL hLK
  let s := min δ (1/2)
  have hs : 0 < s := lt_min hδ (by norm_num)
  have hs' : s ≤ 1/2 := min_le_right _ _
  have herr : 0 < 1/2 - s^3 := by
    linarith [pow_le_pow_left₀ hs.le hs' 3]
  obtain ⟨U,ho,hxU,hUL,hker⟩ := nearby x.val hs hs' hxL
  have hUK := hUL.trans (hLK.trans interior_subset)
  have hU := hUK.trans hKΩ
  have hcl := hL.of_isClosed_subset isClosed_closure (closure_minimal hUL hL.isClosed)
  obtain ⟨z,hz,hfin⟩ := hu.proper (Subtype.val ⁻¹' U) (ho.preimage continuous_subtype_val)
    ⟨x,hxU⟩
  change z.val ∈ U at hz
  refine ⟨U,ho,hcl,hxU,hU,C,fun y hy => hub y (hUK hy),
    mass (1 : Mat n) * (C - (u z).toReal) / (1/2 - s^3),fun f hf hn hle => ?_⟩
  have hsub := support_minorant hU hn hle
  have hc := HasCompactSupport.of_support_subset_isCompact hL (hsub.trans hUL)
  have hlow := heat_ge hf hc hn hs z.val (fun y hy => hker _ hz y (hsub hy))
  have hhigh := hb s hs (min_le_left _ _) hU hUL f hf hn hle z (hUK hz) hfin
  apply (le_div_iff₀ herr).mpr
  linarith

end Hessian.Approx
