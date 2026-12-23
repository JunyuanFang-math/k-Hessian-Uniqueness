import SectionFive

/-! Local version of the compact contact argument in WindowRelaxed.
Only one compact neighborhood of the contact point has to lie in the
given open set, and the extensions outside the domain are arbitrary. -/
open MeasureTheory Filter Topology Set Matrix
noncomputable section
namespace Hessian.Verified.Closure
open Reg

section
variable {X : Type*} [TopologicalSpace X] {p : ℕ → X → ℝ}
private theorem relaxed_gap {K : Set X} (hK : IsCompact K)
    {q : X → ℝ} (hq : Continuous q) (h : ∀ x ∈ K, relaxed p x < ↑(q x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ y ∈ K, p i y ≤ q y - δ := by
  apply hK.induction_on (p := fun S =>
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ y ∈ S, p i y ≤ q y - δ)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ hy => hy.elim⟩
  · rintro _ _ hst ⟨δ,hδ,hd⟩
    exact ⟨δ,hδ,hd.mono fun i hi y hy => hi y (hst hy)⟩
  · rintro _ _ ⟨d,hd,h1⟩ ⟨e,he,h2⟩
    refine ⟨min d e,lt_min hd he,?_⟩
    filter_upwards [h1,h2] with i hi hj y hy
    exact hy.elim (fun h => (hi y h).trans (sub_le_sub_left (min_le_left _ _) _))
      (fun h => (hj y h).trans (sub_le_sub_left (min_le_right _ _) _))
  · intro x hx
    have ht := h x hx
    simp only [relaxed,iInf_lt_iff,EReal.coe_lt_coe_iff] at ht
    obtain ⟨c,⟨U,hU,hu⟩,hc⟩ := ht
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    refine ⟨U ∩ {y | b < q y}, mem_nhdsWithin_of_mem_nhds
      (inter_mem hU ((isOpen_lt continuous_const hq).mem_nhds hb')), b-c,sub_pos.mpr hb,?_⟩
    filter_upwards [hu] with i hi y hy
    exact (hi y hy.1).trans (by linarith only [show b < q y from hy.2])

end


variable {n k : ℕ}
private def quad (x : Point n) (c : ℝ) (p : Point n) (A : Mat n) (y : Point n) :=
  c + p ⬝ᵥ (y-x) + ((y-x) ⬝ᵥ (A *ᵥ (y-x))) / 2

private theorem quad_sum (x : Point n) (c : ℝ) (p : Point n) (A : Mat n) (y : Point n) :
    quad x c p A y = c + (∑ i, p i * (y i - x i)) +
      (∑ i, ∑ j, A i j * (y i - x i) * (y j - x j)) / 2 := by
  simp only [quad, dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem recenter (x : Point n) (c : ℝ) (p : Point n) {A : Mat n}
    (ha : A.IsSymm) (y z : Point n) :
    quad x c p A y = quad z (quad x c p A z) (p + A *ᵥ (z-x)) A y := by
  have he : (z-x) ⬝ᵥ A *ᵥ (y-z) = (A *ᵥ (z-x)) ⬝ᵥ (y-z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ha.eq]
  unfold quad
  rw [show y-x = (z-x)+(y-z) by abel, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_add, add_dotProduct, he, dotProduct_comm (y-z) (A *ᵥ (z-x))]
  ring

private theorem strict_shift (x : Point n) (c : ℝ) (p : Point n) (A : Mat n)
    {y : Point n} (hy : y ≠ x) {ε : ℝ} (hε : 0 < ε) :
    quad x c p A y < quad x c p (A + ε • 1) y := by
  have hp : 0 < (y-x) ⬝ᵥ (y-x) := by
    simpa using dotProduct_star_self_pos_iff.mpr (sub_ne_zero.mpr hy)
  unfold quad
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith only [mul_pos hε hp]

private theorem test (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Set (Point n)} (hK : IsCompact K) {x : Point n} (hx : x ∈ interior K)
    {c : ℝ} {p : Point n} {A : Mat n} (hA : A.IsSymm)
    {a : ℕ → Point n → ℝ}
    (ha : ∀ᶠ i in atTop, ∀ y ∈ K, ContDiffAt ℝ 2 (a i) y ∧ closedCone k (hessian (a i) y))
    (hcenter : relaxed a x = ↑c)
    (hb : ∀ y ∈ K, relaxed a y ≤ ↑(quad x c p A y)) :
    closedCone k A := by
  have hs (ε : ℝ) (hε : 0 < ε) : closedCone k (A + ε • 1) := by
    let B := A + ε • 1
    let q := quad x c p B
    have hB : B.IsSymm := hA.add (Matrix.isSymm_one.smul _)
    have hq : Continuous q := by
      have he : q = fun y => c + (∑ i, p i * (y i - x i)) +
          (∑ i, ∑ j, B i j * (y i-x i) * (y j-x j)) / 2 :=
        funext (quad_sum x c p B)
      rw [he]
      fun_prop
    obtain ⟨δ,hδ,hbdy⟩ := relaxed_gap (hK.diff isOpen_interior) hq
      (p := a) (fun y hy => (hb y hy.1).trans_lt (EReal.coe_lt_coe_iff.mpr
        (strict_shift x c p A (fun h => hy.2 (h.symm ▸ hx)) hε)))
    by_contra hbad
    have hbound : tailBound a x (c-δ/2) := by
      have he : q x = c := by simp [q,quad]
      have hlt : q x < c + δ/2 := by linarith
      refine ⟨K ∩ {y | q y < c + δ/2}, inter_mem (mem_interior_iff_mem_nhds.mp hx)
        ((isOpen_lt hq continuous_const).mem_nhds hlt),?_⟩
      filter_upwards [ha,hbdy] with i hi hi' y hy
      have hcont : ContinuousOn (a i) K :=
        fun z hz => (hi z hz).1.continuousAt.continuousWithinAt
      obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨x,interior_subset hx⟩
        (hcont.sub hq.continuousOn)
      have hmax' (y) (hy : y ∈ K) : a i y - q y ≤ a i z - q z := hmax hy
      by_cases hin : z ∈ interior K
      · exfalso
        apply hbad
        have had := Approx.smooth_phi_on hk hkn isOpen_interior
          (fun y hy => (hi y (interior_subset hy)).1)
          (fun y hy => (hi y (interior_subset hy)).2)
        apply had.test ⟨z,hin⟩ (a i z) (p + B *ᵥ (z-x)) B hB
        refine ⟨rfl,Eventually.of_forall fun y => EReal.coe_le_coe_iff.mpr ?_⟩
        change a i y.val ≤ a i z + (∑ j, (p+B *ᵥ (z-x)) j * (y.val j-z j)) +
          (∑ j, ∑ l, B j l * (y.val j-z j) * (y.val l-z l)) / 2
        rw [← quad_sum]
        have hv := hmax' y.val (interior_subset y.property)
        dsimp only [q] at hv
        rw [recenter x c p hB y.val z] at hv
        unfold quad at hv ⊢
        linarith
      · linarith only [hmax' y hy.1, hi' z ⟨hz,hin⟩, show q y < c + δ/2 from hy.2]
    have hle := relaxed_le hbound
    rw [hcenter,EReal.coe_le_coe_iff] at hle
    linarith
  intro j hj hjk
  rw [Sigma.sigma_eq]
  have ht : Tendsto (fun ε : ℝ => A + ε • 1) (𝓝[>] 0) (𝓝 A) := by
    have hd : Continuous (fun ε : ℝ => A + ε • 1) := by fun_prop
    simpa using (hd.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ((MatrixPart.continuous_sigma j).continuousAt.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [Function.comp_apply, Sigma.sigma_eq] using hs ε hε j hj hjk


/-- Viscosity test for the restriction of the upper relaxed limit. -/
theorem local_phi {Ω : Set (Point n)} (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {a : ℕ → Point n → ℝ}
    (ha : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, ∀ y ∈ K,
      ContDiffAt ℝ 2 (a i) y ∧ closedCone k (hessian (a i) y))
    (ht : ∀ x ∈ Ω, relaxed a x ≠ ⊤) (hf : ∀ᵐ x ∂dx Ω, relaxed a x.val ≠ ⊥) :
    Phi k (fun x : Ω => relaxed a x.val) := by
  refine ⟨(relaxed_upper a).comp continuous_subtype_val,fun x => ht x.val x.property,?_,?_⟩
  · intro S hS hn
    have hpos : 0 < dx Ω S := by
      rw [dx, ho.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
      exact (ho.isOpenMap_subtype_val S hS).measure_pos volume (hn.image _)
    by_contra h
    exact hpos.not_ge ((measure_mono (show S ⊆ {y : Ω | ¬ relaxed a y.val ≠ ⊥} from
      fun y hy he => h ⟨y,hy,he⟩)).trans_eq (ae_iff.mp hf))
  rintro x c p A hA ⟨he,hh⟩
  have hnb : ∀ᶠ y in 𝓝 x.val, relaxed a y ≤ ↑(quad x.val c p A y) := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    filter_upwards [hh] with y hy
    rwa [quad_sum]
  obtain ⟨K,hK,hx,hsub⟩ := exists_compact_subset (isOpen_interior (s :=
    Ω ∩ {y | relaxed a y ≤ ↑(quad x.val c p A y)}))
    (mem_interior_iff_mem_nhds.mpr (inter_mem (ho.mem_nhds x.property) hnb))
  exact test hk hkn hK hx hA (ha K hK (fun _ hy => (interior_subset (hsub hy)).1)) he
    (fun _ hy => (interior_subset (hsub hy)).2)

end Hessian.Verified.Closure
