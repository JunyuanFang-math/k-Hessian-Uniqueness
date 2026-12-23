import Hessian.ApproxLocal
import Hessian.Locality
import Hessian.Chain

/-! Equivalence of the representative definition with smooth viscosity
tests and componentwise properness. -/
open Filter Topology Set MeasureTheory Matrix Metric
open scoped ENNReal
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

structure PaperPhi (k : ℕ) (u : FieldOn Ω) : Prop where
  upper : UpperSemicontinuous u
  noTop : ∀ x, u x ≠ ⊤
  proper : ∀ x : Ω, ∃ y ∈ connectedComponent x, u y ≠ ⊥
  test : ∀ x : Ω, ∀ f : Point n → ℝ, ContDiffAt ℝ 2 f x.val →
    u x = ↑(f x.val) → (∀ᶠ y in 𝓝 x, u y ≤ ↑(f y.val)) → closedCone k (hessian f x.val)

namespace PaperPhi

private def poly (x : Point n) (c : ℝ) (p : Point n) (A : Mat n) (y : Point n) :=
  c + (∑ i, p i * (y i - x i)) + (∑ i, ∑ j, A i j * (y i - x i) * (y j - x j)) / 2

private theorem smooth (x : Point n) (c : ℝ) (p : Point n) (A : Mat n) :
    ContDiff ℝ 2 (poly x c p A) := by
  have h (i : Fin n) : ContDiff ℝ 2 (fun y : Point n => y i - x i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const
  exact (contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (h i))).add
    ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_const.mul (h i)).mul (h j)).div_const 2)

private theorem coordD (x y v : Point n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (y + t • v) i - x i) (v i) 0 := by
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (y i)).sub_const (x i))

private theorem polyD (x : Point n) (c : ℝ) (p : Point n) (A : Mat n) (y v : Point n) :
    fderiv ℝ (poly x c p A) y v = (∑ i, p i * v i) +
      (∑ i, ∑ j, (A i j * v i * (y j - x j) + A i j * (y i - x i) * v j)) / 2 := by
  have h := Chain.along ((smooth x c p A).differentiable (by norm_num) y) v
  have ht := ((HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (coordD x y v i).const_mul (p i)).const_add c).add
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ => ((coordD x y v i).const_mul (A i j)).mul (coordD x y v j)).div_const 2)
  simpa only [zero_smul,add_zero] using h.unique ht

private theorem polyH (x : Point n) (c : ℝ) (p : Point n) {A : Mat n} (hA : A.IsSymm) :
    hessian (poly x c p A) x = A := by
  ext i j
  let e (i : Fin n) : Point n := Pi.single i (1 : ℝ)
  have h := Chain.along_differential ((smooth x c p A).contDiffAt (x := x)) (e i) (e j)
  simp_rw [polyD] at h
  have ht := ((HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      ((coordD x x (e i) l).const_mul (A r l * e j r)).add
        (((coordD x x (e i) r).const_mul (A r l)).mul_const (e j l))).div_const 2).const_add
          (∑ r, p r * e j r)
  change ((fderiv ℝ (fderiv ℝ (poly x c p A)) x) (e i)) (e j) = A i j
  rw [h.unique ht]
  simp [e,Pi.single_apply,Finset.sum_add_distrib,hA.apply i j]

theorem quadratic (hu : PaperPhi k u) (x : Ω) (c : ℝ) (p : Point n) (A : Mat n)
    (hA : A.IsSymm) (ht : touches u x c p A) : closedCone k A := by
  have h := hu.test x (poly x.val c p A) (smooth _ _ _ _).contDiffAt
    (by simpa [poly] using ht.1) ht.2
  rwa [polyH _ _ _ hA] at h

private theorem cut (hΩ : IsOpen Ω) (hu : PaperPhi k u) (d : ℝ) :
    Phi k (u ⊔ fun _ => ↑d) := by
  have hv : Phi k (fun _ : Ω => ↑d) := by
    simpa using Locality.add_constant (Locality.zero_admissible (k := k) hΩ) d
  refine ⟨hu.upper.sup hv.upper, ?_, ?_, ?_⟩
  · intro x
    exact (max_lt (lt_top_iff_ne_top.mpr (hu.noTop x)) (EReal.coe_lt_top d)).ne
  · rintro U _ ⟨x,hx⟩
    exact ⟨x,hx,((EReal.bot_lt_coe d).trans_le le_sup_right).ne'⟩
  · rintro x c p A hA ⟨he,hab⟩
    rw [Pi.sup_apply] at he
    rcases le_total (u x) (↑d : EReal) with h | h
    · rw [sup_eq_right.mpr h] at he
      exact hv.test x c p A hA ⟨he,hab.mono fun y hy => le_trans le_sup_right hy⟩
    · rw [sup_eq_left.mpr h] at he
      exact hu.quadratic x c p A hA ⟨he,hab.mono fun y hy => le_trans le_sup_left hy⟩


open Approx

/- The radius in the local heat estimate depends on the two compact
windows and is common to all lower truncations of the field. -/
private theorem uniform_bound {K : Set (Point n)} {B : Mat n} (hΩ : IsOpen Ω) (hb : B.PosDef)
    (hp : ∀ A : Mat n, A.IsSymm → closedCone k A → 0 ≤ (B * A).trace)
    (hc : IsCompact K) (hi : K ⊆ Ω)
    {L : Set (Point n)} (hl : IsCompact L) (hlk : L ⊆ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : FieldOn Ω, Phi k u → ∀ C : ℝ, (∀ y : Ω, y.val ∈ K → u y ≤ ↑C) →
    ∀ s : ℝ, 0 < s → s ≤ δ → ∀ {U : Set (Point n)} (hU : U ⊆ Ω),
    U ⊆ L → ∀ f : Point n → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    (∀ x, ENNReal.ofReal (f x) ≤ gap u C hU x) →
    ∀ x : Ω, x.val ∈ K → u x ≠ ⊥ →
    heat B f s x.val ≤ mass B * (C - (u x).toReal) + (∫ y, f y) * s^3 := by
  obtain ⟨d,hd,hsep⟩ := hl.exists_thickening_subset_open isOpen_interior hlk
  obtain ⟨δ,hδ,htail⟩ := ker_tail hb hd
  refine ⟨δ,hδ,?_⟩
  intro u hu C hub s hs hsδ U hU hul f hf hn hle x hx hxf
  have hsupp := support_minorant hU hn hle
  have hcf := HasCompactSupport.of_support_subset_isCompact hl (hsupp.trans hul)
  have hm := mass_pos hb
  let D := (∫ y, f y) * s^3
  have hD : 0 ≤ D := mul_nonneg (integral_nonneg hn) (pow_nonneg hs.le _)
  have h0 (y : Ω) (hy : y.val ∈ K) :
      u y ≤ ↑(C + D / mass B - heat B f 0 y.val / mass B) := by
    rw [heat_zero, mul_div_cancel_left₀ _ hm.ne']
    by_cases hyf : u y = ⊥
    · simp [hyf]
    have hye := EReal.coe_toReal (hu.noTop y) hyf
    have hcy := hub y hy
    rw [← hye, EReal.coe_le_coe_iff] at hcy ⊢
    have hfy : f y.val ≤ C - (u y).toReal := by
      by_cases hf0 : f y.val = 0
      · exact hf0.le.trans (sub_nonneg.mpr hcy)
      have h := hle y.val
      rwa [real_gap hu hU y (hsupp hf0) hyf,
        ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hcy)] at h
    linarith [div_nonneg hD hm.le]
  have hbd (t : ℝ) (ht : t ∈ Icc 0 s) (y : Ω) (hy : y.val ∈ K)
      (hyb : y.val ∉ interior K) :
      u y ≤ ↑(C + D / mass B - heat B f t y.val / mass B) := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      exact h0 y hy
    have ht' : heat B f t y.val ≤ D := by
      rw [show D = s^3 * (∫ y, f y) from mul_comm _ _]
      apply heat_le hf hcf hn h
      intro z hz
      apply le_trans _ (pow_le_pow_left₀ h.le ht.2 3)
      apply htail t h (ht.2.trans hsδ)
      by_contra! hz'
      rw [← dist_eq_norm] at hz'
      exact hyb (hsep (mem_thickening_iff.mpr ⟨z,hul (hsupp hz),hz'⟩))
    exact (hub y hy).trans (EReal.coe_le_coe_iff.mpr
      (by linarith [div_le_div_of_nonneg_right ht' hm.le]))
  have h := compare_heat hΩ hu hp hc hi hs (heat_continuous hb hf hcf).continuousOn
    (heat_pde hb hf hcf) hm h0 hbd x hx
  rw [← EReal.coe_toReal (hu.noTop x) hxf, EReal.coe_le_coe_iff] at h
  field_simp at h
  change heat B f s x.val ≤ mass B * (C - (u x).toReal) + D
  linarith

private theorem nearby (x : Point n) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    {L : Set (Point n)} (hx : x ∈ interior L) :
    ∃ U : Set (Point n), IsOpen U ∧ x ∈ U ∧ U ⊆ L ∧
      ∀ z ∈ U, ∀ y ∈ U, 1/2 ≤ ker 1 s (z-y) := by
  let g := fun p : Point n × Point n => ker 1 s (p.1 - p.2)
  have hg : Continuous g := (ker_cont 1 s).comp (continuous_fst.sub continuous_snd)
  have h0 : 1 ≤ g (x,x) := by
    simp only [g,sub_self,Approx.ker,Approx.q,mulVec_zero,dotProduct_zero,neg_zero,zero_div,Real.exp_zero]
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

/-- Finite points are dense in each component that contains one.
Otherwise an arbitrarily large continuous bump on a patch of poles
would violate the heat estimate at a nearby finite point. -/
private theorem open_closure (hk : 1 ≤ k) (hΩ : IsOpen Ω) (hu : PaperPhi k u) :
    IsOpen (closure {x | u x ≠ ⊥}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K,hK,hxK,hKΩ⟩ := exists_compact_subset hΩ x.property
  obtain ⟨L,hL,hxL,hLK⟩ := exists_compact_subset isOpen_interior hxK
  obtain ⟨C,hub⟩ := compact_upper (cut hΩ hu 0) hK hKΩ
  obtain ⟨δ,hδ,hb⟩ := uniform_bound hΩ PosDef.one (identity_dual hk) hK hKΩ hL hLK
  let s := min δ (1/2)
  have hs : 0 < s := lt_min hδ (by norm_num)
  have hs' : s ≤ 1/2 := min_le_right _ _
  have herr : 0 < 1/2 - s^3 := by
    linarith [pow_le_pow_left₀ hs.le hs' 3]
  obtain ⟨U,ho,hxU,hUL,hker⟩ := nearby x.val hs hs' hxL
  have hUK := hUL.trans (hLK.trans interior_subset)
  have hU := hUK.trans hKΩ
  have ho' := ho.preimage (continuous_subtype_val (p := fun z => z ∈ Ω))
  obtain ⟨z,hz,hfin⟩ := _root_.mem_closure_iff.mp hx _ ho' hxU
  change u z ≠ ⊥ at hfin
  change z.val ∈ U at hz
  refine mem_of_superset (ho'.mem_nhds (show x.val ∈ U from hxU)) ?_
  intro y hy
  apply _root_.mem_closure_iff.mpr
  intro V hV hyV
  by_contra hnone
  have hbot (w : Ω) (hw : w ∈ V) : u w = ⊥ := by
    by_contra hn
    exact hnone ⟨w,hw,hn⟩
  let W := U ∩ (Subtype.val '' V)
  have hW : IsOpen W := ho.inter (hΩ.isOpenMap_subtype_val V hV)
  have hyW : y.val ∈ W := ⟨hy,y,hyV,rfl⟩
  obtain ⟨f,hf1,hfc,hfs,hfv⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := y.val)) hW (singleton_subset_iff.mpr hyW)
  have hpos : 0 < ∫ w, f w := integral_pos_of_integrable_nonneg_ne_zero
    f.continuous (f.continuous.integrable_of_hasCompactSupport (hasCompactSupport_def.mpr hfc))
    (fun t => (hfv t).1) (x := y.val) (by rw [hf1 (mem_singleton _)]; exact one_ne_zero)
  let R := mass (1 : Mat n) * (C - (u z).toReal)
  obtain ⟨M,hM,hlarge⟩ : ∃ M : ℝ, 0 < M ∧ R < M * ((1/2 - s^3) * ∫ w, f w) := by
    have hp := mul_pos herr hpos
    refine ⟨|R| / ((1/2 - s^3) * ∫ w, f w) + 1, by positivity, ?_⟩
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    linarith [le_abs_self R]
  let d := min 0 (min (u z).toReal (C-M))
  let v := u ⊔ fun _ => (↑d : EReal)
  have hv : Phi k v := cut hΩ hu d
  have hvC (w : Ω) (hw : w.val ∈ K) : v w ≤ ↑C :=
    le_trans (sup_le_sup_left (EReal.coe_le_coe_iff.mpr (show d ≤ 0 from min_le_left _ _)) _)
      (hub w hw)
  have hvz : v z = u z := by
    apply sup_eq_left.mpr
    rw [← EReal.coe_toReal (hu.noTop z) hfin]
    exact EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans (min_le_left _ _))
  let g (w : Point n) := M * f w
  have hg : Continuous g := continuous_const.mul f.continuous
  have hn (w) : 0 ≤ g w := mul_nonneg hM.le (hfv w).1
  have hgs : Function.support g ⊆ W := by
    intro w hw
    apply hfs
    apply subset_closure
    exact Function.mem_support.mpr (fun he => hw (by simp [g,he]))
  have hle (w) : ENNReal.ofReal (g w) ≤ gap v C hU w := by
    by_cases hw : g w = 0
    · simp [hw]
    obtain ⟨hwU,t,ht,rfl⟩ := hgs hw
    have he : v t = ↑d := by simp [v,hbot t ht]
    rw [real_gap hv hU t hwU (he ▸ EReal.coe_ne_bot _), he, EReal.toReal_coe]
    apply ENNReal.ofReal_le_ofReal
    have hdc : d ≤ C - M := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_of_le_one_right hM.le (hfv t.val).2).trans (by linarith)
  have hcf := HasCompactSupport.of_support_subset_isCompact hL
    (hgs.trans (inter_subset_left.trans hUL))
  have hlo := heat_ge hg hcf hn hs z.val (fun w hw => hker _ hz w (hgs hw).1)
  have hhi := hb v hv C hvC s hs (min_le_left _ _) hU hUL g hg hn hle z (hUK hz)
    (by rwa [hvz])
  rw [hvz] at hhi
  have he : (∫ w, g w) = M * ∫ w, f w := integral_const_mul M f
  rw [he] at hlo hhi
  unfold R at hlarge
  linarith

end PaperPhi

theorem paperPhi_iff (hk : 1 ≤ k) (_hkn : k ≤ n) (hΩ : IsOpen Ω) :
    PaperPhi k u ↔ Phi k u := by
  constructor
  · intro hu
    refine ⟨hu.upper,hu.noTop,?_,hu.quadratic⟩
    rintro V hV ⟨x,hx⟩
    have hop : IsClopen (closure {x | u x ≠ ⊥}) := ⟨isClosed_closure,hu.open_closure hk hΩ⟩
    have hmem : x ∈ closure {x | u x ≠ ⊥} := by
      by_contra h
      obtain ⟨y,hy,hf⟩ := hu.proper x
      exact (hop.compl.connectedComponent_subset h hy) (subset_closure hf)
    exact _root_.mem_closure_iff.mp hmem V hV hx
  · intro hu
    let _ := hΩ.locallyConnectedSpace
    exact ⟨hu.upper,hu.noTop,fun x => hu.proper _ isOpen_connectedComponent
      ⟨x,mem_connectedComponent⟩,fun _ _ hd he hl => Approx.test_smooth hu hd he hl⟩

end Hessian
