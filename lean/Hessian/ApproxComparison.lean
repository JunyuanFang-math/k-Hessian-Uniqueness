import Hessian.ApproxTest

/-! Comparison with heat barriers by smooth upper tests. -/

open Filter Set
open scoped Topology
noncomputable section
namespace Hessian.Approx

variable {n k : ℕ}

private lemma affine_hessian {f : Point n → ℝ} (hf : ContDiff ℝ 2 f)
    (d c : ℝ) (x : Point n) :
    hessian (fun z => d + c * f z) x = c • hessian f x := by
  have hd : fderiv ℝ (fun z => d + c * f z) = c • fderiv ℝ f := by
    funext z
    rw [fderiv_const_add, fderiv_const_mul (hf.differentiable (by norm_num) z)]
    rfl
  have hd' := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  ext i j
  rw [hessian, hessian, hd, fderiv_const_smul hd']
  rfl

/-- The derivative at a maximum reached from the left is nonnegative. -/
private lemma time_deriv_nonneg {f : ℝ → ℝ} {d t : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f d t) (h : ∀ r ∈ Icc 0 t, f r ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with r hr h0
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h r ⟨le_of_lt h0, le_of_lt hr⟩))
    (sub_nonpos.mpr (le_of_lt hr))

private lemma le_sub {u : EReal} {a b : ℝ} : u ≤ ↑(a - b) ↔ u + ↑b ≤ ↑a := by
  rw [EReal.coe_sub]
  exact EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

private lemma trace_nonpos {Ω : Set (Point n)} {u : FieldOn Ω} (hu : Phi k u)
    {B : Mat n} (hp : ∀ C : Mat n, C.IsSymm → closedCone k C → 0 ≤ (B * C).trace)
    {f : Point n → ℝ} (hf : ContDiff ℝ 2 f)
    {x : Ω} {a m c : ℝ} (hm : 0 < m) (hx : u x = ↑a)
    (h : ∀ᶠ y in 𝓝 x, u y + ↑(f y.val / m - c) ≤ u x + ↑(f x.val / m - c)) :
    (B * hessian f x.val).trace ≤ 0 := by
  let d := a + f x.val / m
  let g := fun z => d + (-m⁻¹) * f z
  have hg : ContDiffAt ℝ 2 g x.val :=
    (contDiff_const.add (contDiff_const.mul hf)).contDiffAt
  have he : u x = ↑(g x.val) := by
    rw [hx]
    congr 1
    dsimp only [d, g]
    ring
  have hle : ∀ᶠ y in 𝓝 x, u y ≤ ↑(g y.val) := by
    filter_upwards [h] with y hy
    rw [hx, ← EReal.coe_add, ← le_sub] at hy
    convert hy using 3
    dsimp only [d, g]
    ring
  have hsym : (hessian g x.val).IsSymm := by
    ext i j
    exact hg.isSymmSndFDerivAt (by simp) _ _
  have htr := hp _ hsym (test_smooth hu hg he hle)
  dsimp only [g] at htr
  rw [affine_hessian hf, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
  exact nonpos_of_mul_nonneg_right htr (neg_lt_zero.mpr (inv_pos.mpr hm))

/-- Compare a viscosity k-convex function with a smooth heat barrier on a compact set.
The strict perturbation in time allows a maximum at the final time. -/
theorem compare_heat {Ω : Set (Point n)} {u : FieldOn Ω} (hΩ : IsOpen Ω) (hu : Phi k u)
    {B : Mat n} (hp : ∀ C : Mat n, C.IsSymm → closedCone k C → 0 ≤ (B * C).trace)
    {K : Set (Point n)} (hc : IsCompact K) (hi : K ⊆ Ω) {s : ℝ} (hs : 0 < s)
    {F : ℝ → Point n → ℝ} (hf : ContinuousOn (Function.uncurry F) (Icc 0 s ×ˢ K))
    (hpde : ∀ t, 0 < t → ∀ x, ContDiff ℝ 2 (F t) ∧
      HasDerivAt (fun r => F r x) (t / 2 * (B * hessian (F t) x).trace) t)
    {m C : ℝ} (hm : 0 < m)
    (h0 : ∀ x : Ω, x.val ∈ K → u x ≤ ↑(C - F 0 x.val / m))
    (hb : ∀ t ∈ Icc 0 s, ∀ x : Ω, x.val ∈ K → x.val ∉ interior K →
      u x ≤ ↑(C - F t x.val / m)) :
    ∀ x : Ω, x.val ∈ K → u x ≤ ↑(C - F s x.val / m) := by
  intro z hz
  by_contra! hfail
  have hcont : Continuous (fun ε : ℝ => (↑(C - (F s z.val / m - ε*s)) : EReal)) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  have hv := hcont.continuousWithinAt (x := 0) (s := Ioi 0)
  obtain ⟨ε,hε,hgt⟩ := (eventually_mem_nhdsWithin.and
    (hv.tendsto.eventually (gt_mem_nhds (by simpa using hfail : _ < u z)))).exists
  change 0 < ε at hε
  change (↑(C - (F s z.val / m - ε*s)) : EReal) < u z at hgt
  let S : Set (ℝ × Ω) := Icc 0 s ×ˢ ((Subtype.val : Ω → Point n) ⁻¹' K)
  have hS : IsCompact S := by
    apply isCompact_Icc.prod
    rw [hΩ.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff,
      image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
    exact hc
  let q := fun t x => F t x / m - ε*t
  have hq : ContinuousOn (fun p : ℝ × Ω => ↑(q p.1 p.2.val) : ℝ × Ω → EReal) S := by
    have hF : ContinuousOn (fun p : ℝ × Ω => F p.1 p.2.val) S :=
      hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun _ h => h)
    exact continuous_coe_real_ereal.comp_continuousOn ((hF.div_const _).sub
      (continuous_const.mul continuous_fst).continuousOn)
  let v := fun p : ℝ × Ω => u p.2 + ↑(q p.1 p.2.val)
  have huS : UpperSemicontinuousOn v S :=
    ((hu.upper.comp continuous_snd).upperSemicontinuousOn S).add' hq.upperSemicontinuousOn
      (fun _ _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
        (.inr (EReal.coe_ne_top _)))
  have hzS : (s,z) ∈ S := ⟨⟨hs.le,le_rfl⟩,hz⟩
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hmax⟩ := huS.exists_isMaxOn ⟨_,hzS⟩ hS
  change t ∈ Icc 0 s at ht
  change x.val ∈ K at hx
  have hstrict : (↑C : EReal) < u x + ↑(q t x.val) :=
    lt_of_lt_of_le (lt_of_not_ge fun h => hgt.not_ge (le_sub.mpr h)) (hmax hzS)
  have hpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    subst t
    apply hstrict.not_ge
    simpa [q] using le_sub.mp (h0 x hx)
  have hxin : x.val ∈ interior K := by
    by_contra h
    apply hstrict.not_ge
    apply le_sub.mp
    refine (hb t ht x hx h).trans (EReal.coe_le_coe_iff.mpr ?_)
    exact sub_le_sub_left (sub_le_self _ (mul_nonneg hε.le hpos.le)) _
  have hfin : u x ≠ ⊥ := by
    intro h
    simp [h] at hstrict
  have ha : u x = ↑(u x).toReal := (EReal.coe_toReal (hu.noTop x) hfin).symm
  obtain ⟨hsmooth,hderiv⟩ := hpde t hpos x.val
  have htr : (B * hessian (F t) x.val).trace ≤ 0 := by
    apply trace_nonpos hu hp hsmooth hm ha (c := ε*t)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hxin)] with y hy
    exact hmax (show (t,y) ∈ S from ⟨ht,hy⟩)
  have htmax (r : ℝ) (hr : r ∈ Icc 0 t) : q r x.val ≤ q t x.val := by
    have h : u x + ↑(q r x.val) ≤ u x + ↑(q t x.val) :=
      hmax (show (r,x) ∈ S from ⟨⟨hr.1,hr.2.trans ht.2⟩,hx⟩)
    rwa [ha, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_add_iff_left] at h
  have hd := time_deriv_nonneg hpos
    ((hderiv.div_const m).sub ((hasDerivAt_id' t).const_mul ε)) htmax
  have hn := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t / 2 by positivity) htr) hm.le
  linarith

end Hessian.Approx
