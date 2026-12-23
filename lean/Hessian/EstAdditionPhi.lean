import Hessian.ApproxAdmissible
import Hessian.Homogeneity

/-! Local decreasing approximation and stability under addition of viscosity fields. -/

open MeasureTheory Filter Topology Set Matrix
open scoped ContDiff
noncomputable section
namespace Hessian.Addition

variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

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

private theorem uniform_below {K : Set (Point n)} (hc : IsCompact K)
    {a : ℕ → Point n → ℝ} (ha : ∀ i, Continuous (a i))
    (hm : ∀ y ∈ K, Antitone fun i => a i y)
    {q : Point n → ℝ} (hq : Continuous q) (h : ∀ y ∈ K, ∃ i, a i y < q y) :
    ∃ i, ∀ y ∈ K, a i y < q y := by
  suffices h' : ∀ᶠ i in atTop, ∀ y ∈ K, a i y < q y from h'.exists
  apply hc.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ y ∈ S, a i y < q y)
  · simp
  · exact fun _ _ h hs => hs.mono fun _ hi y hy => hi y (h hy)
  · intro _ _ h₁ h₂
    filter_upwards [h₁,h₂] with i hi₁ hi₂ y hy
    exact hy.elim (hi₁ y) (hi₂ y)
  · intro y hy
    obtain ⟨i,hi⟩ := h y hy
    refine ⟨{z | a i z < q z} ∩ K, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_,(isOpen_lt (ha i) hq).mem_nhds hi,Subset.rfl⟩,?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj z hz
    exact (hm z hz.2 hj).trans_lt hz.1

private theorem compact_test (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Set (Point n)} (hK : IsCompact K) {x : Point n} (hx : x ∈ interior K)
    {c : ℝ} {p : Point n} {A : Mat n} (hA : A.IsSymm)
    {a : ℕ → Point n → ℝ} (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hc : ∀ i, ∀ y ∈ K, closedCone k (hessian (a i) y))
    (hm : ∀ y ∈ K, Antitone fun i => a i y)
    (hcenter : ∀ i, c ≤ a i x)
    (hb : ∀ y ∈ K, ∀ d : ℝ, quad x c p A y < d → ∃ i, a i y < d) :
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
    obtain ⟨i,hi⟩ := uniform_below (hK.diff isOpen_interior)
      (fun j => (ha j).continuous) (fun y hy => hm y hy.1) hq
      (fun y hy => hb y hy.1 _ (strict_shift x c p A (fun h => hy.2 (h.symm ▸ hx)) hε))
    obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨x,interior_subset hx⟩
      ((ha i).continuous.sub hq).continuousOn
    have hmax' (y) (hy : y ∈ K) : a i y - q y ≤ a i z - q z := hmax hy
    have hin : z ∈ interior K := by
      by_contra h
      have he : q x = c := by simp [q,quad]
      linarith only [hmax' x (interior_subset hx), he, hcenter i, hi z ⟨hz,h⟩]
    have had := Approx.smooth_phi hk hkn isOpen_interior (ha i)
      (fun y hy => hc i y (interior_subset hy))
    apply had.test ⟨z,hin⟩ (a i z) (p + B *ᵥ (z-x)) B hB
    refine ⟨rfl,Eventually.of_forall fun y => EReal.coe_le_coe_iff.mpr ?_⟩
    change a i y.val ≤ a i z + (∑ j, (p+B *ᵥ (z-x)) j * (y.val j-z j)) +
      (∑ j, ∑ l, B j l * (y.val j-z j) * (y.val l-z l)) / 2
    rw [← quad_sum]
    have he := hmax' y.val (interior_subset y.property)
    dsimp only [q] at he
    rw [recenter x c p hB y.val z] at he
    unfold quad at he ⊢
    linarith
  intro j hj hjk
  rw [Sigma.sigma_eq]
  have ht : Tendsto (fun ε : ℝ => A + ε • 1) (𝓝[>] 0) (𝓝 A) := by
    have hd : Continuous (fun ε : ℝ => A + ε • 1) := by fun_prop
    simpa using (hd.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ((MatrixPart.continuous_sigma j).continuousAt.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [Function.comp_apply, Sigma.sigma_eq] using hs ε hε j hj hjk

theorem hessian_sum {f g : Point n → ℝ} {x : Point n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessian (f+g) x = hessian f x + hessian g x := by
  have he : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hy'
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  have hd {a : Point n → ℝ} (ha : ContDiffAt ℝ 2 a x) :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold hessian
  rw [he.fderiv_eq, fderiv_add (hd hf) (hd hg)]
  rfl

theorem admissible {f : Point n → ℝ} {x : Point n}
    (hf : ContDiffAt ℝ 2 f x) (hc : closedCone k (hessian f x)) :
    Chain.Admissible k (hessian f x) := by
  refine ⟨?_,hc⟩
  ext i j
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- The pointwise sum has an admissible representative even at a common pole. -/
theorem phi_sum (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hv : Phi k v) : Phi k (u+v) := by
  have hadd (x : Ω) : ContinuousAt (fun p : EReal × EReal => p.1+p.2) (u x,v x) :=
    EReal.continuousAt_add (.inl (hu.noTop x)) (.inr (hv.noTop x))
  refine ⟨hu.upper.add' hv.upper hadd, fun x => EReal.add_ne_top (hu.noTop x) (hv.noTop x),
    ?_, ?_⟩
  · intro S ho hn
    have hpos : 0 < dx Ω S := by
      rw [dx, hΩ.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
      exact (hΩ.isOpenMap_subtype_val S ho).measure_pos volume (hn.image _)
    have ha : ∀ᵐ y ∂dx Ω, (u+v) y ≠ ⊥ := by
      filter_upwards [(Approx.local_integrability hk hΩ hu).1,
        (Approx.local_integrability hk hΩ hv).1] with y hy hy'
      exact fun h => (EReal.add_eq_bot_iff.mp h).elim hy hy'
    by_contra h
    exact hpos.not_ge ((measure_mono (show S ⊆ {y | ¬(u+v) y ≠ ⊥} from
      fun y hy he => h ⟨y,hy,he⟩)).trans_eq (ae_iff.mp ha))
  rintro x c p A hA ⟨he,hh⟩
  have hnb : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Ω, (u+v) ⟨y,hy⟩ ≤ ↑(quad x.val c p A y) := by
    rw [← hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
    filter_upwards [hh] with y hy _
    rwa [quad_sum]
  obtain ⟨K,hK,hx,hsub⟩ := exists_compact_subset (isOpen_interior (s :=
    Ω ∩ {y | ∀ hy : y ∈ Ω, (u+v) ⟨y,hy⟩ ≤ ↑(quad x.val c p A y)}))
    (mem_interior_iff_mem_nhds.mpr (inter_mem (hΩ.mem_nhds x.property) hnb))
  have hKΩ : K ⊆ Ω := hsub.trans (interior_subset.trans inter_subset_left)
  let L : Set Ω := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [show Subtype.val '' L = K from image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  obtain ⟨a,ha,hca,hma,hla⟩ := TW2.decreasing_approximation hk hkn hΩ hu L hL
  obtain ⟨b,hb,hcb,hmb,hlb⟩ := TW2.decreasing_approximation hk hkn hΩ hv L hL

  have hs (y : Ω) (hy : y ∈ L) :
      Tendsto (fun i => (↑((a i+b i) y.val) : EReal)) atTop (𝓝 ((u+v) y)) := by
    simp only [Pi.add_apply, EReal.coe_add]
    exact (hadd y).tendsto.comp ((hla y hy).prodMk_nhds (hlb y hy))
  have hm (y : Ω) (hy : y ∈ L) : Antitone fun i => (a i+b i) y.val :=
    fun _ _ hij => add_le_add (hma y hy hij) (hmb y hy hij)
  have ha' (i) : ContDiff ℝ 2 (a i) := (ha i).of_le (by simp)
  have hb' (i) : ContDiff ℝ 2 (b i) := (hb i).of_le (by simp)
  refine compact_test hk hkn hK hx (c := c) (p := p) hA (a := fun i => a i+b i)
    (fun i => (ha' i).add (hb' i)) ?_ (fun y hy => hm ⟨y,hKΩ hy⟩ hy) ?_ ?_
  · intro i y hy
    rw [hessian_sum (ha' i).contDiffAt (hb' i).contDiffAt]
    exact ((admissible (ha' i).contDiffAt (hca i ⟨y,hKΩ hy⟩ hy)).add
      (admissible (hb' i).contDiffAt (hcb i ⟨y,hKΩ hy⟩ hy)) (ConeAddition.mixed hkn)).2
  · intro i
    have hx' : x ∈ L := show x.val ∈ K from interior_subset hx
    have hanti : Antitone fun i => (↑((a i+b i) x.val) : EReal) :=
      fun _ _ hij => EReal.coe_le_coe_iff.mpr (hm x hx' hij)
    exact EReal.coe_le_coe_iff.mp (he.symm.le.trans (hanti.le_of_tendsto (hs x hx') i))
  · intro y hy d hd
    have hle := (interior_subset (hsub hy)).2 (hKΩ hy)
    obtain ⟨i,hi⟩ := ((hs ⟨y,hKΩ hy⟩ hy).eventually
      (gt_mem_nhds (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hd)))).exists
    exact ⟨i,EReal.coe_lt_coe_iff.mp hi⟩

end Hessian.Addition
