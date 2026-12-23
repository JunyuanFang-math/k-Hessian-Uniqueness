import Hessian.EstTest
import Hessian.EstMix

/-! Comparison of two smooth Hessian measures against a compactly supported test. -/
open MeasureTheory Filter Set Hessian.MatrixPart Hessian.SmoothIBP
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace TW2
variable {n k j : ℕ} {U W : Set (Space n)} {u f φ v w : FieldFn n}

/-- The skew combination of the two test fields cancels the first-order terms. -/
private theorem switch_pair (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hc : ContDiffOn ℝ 2 φ U) (u : FieldFn n) (j : ℕ) {x : Space n} (hx : x ∈ U) :
    pairD j u (fun l y => gradField φ f l y - gradField f φ l y) x =
      φ x * trPair (tensor (hess u x) j) (hess f x) -
      f x * trPair (tensor (hess u x) j) (hess φ x) := by
  let T := tensor (hess u x) j
  have hsym (i l : Fin n) : T i l = T l i :=
    congrArg (fun A : Mat n => A l i) (polar_symm (fun p => newtonForm (hess u x) p j))
  have hc' := hc.of_le one_le_two
  have hf' := hf.of_le one_le_two
  have hprod (i l : Fin n) :
      dir (basisVec i) (fun y => gradField φ f l y - gradField f φ l y) x =
      dir (basisVec i) φ x * dir (basisVec l) f x + φ x * hess f x i l -
      (dir (basisVec i) f x * dir (basisVec l) φ x + f x * hess φ x i l) := by
    have hd {g : FieldFn n} (hg : ContDiffOn ℝ 1 g U) :=
      (hg.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    rw [dir, fderiv_fun_sub (hd (gradField_cd hU hf hc' l))
      (hd (gradField_cd hU hc hf' l)), sub_apply]
    change dir (basisVec i) (gradField φ f l) x - dir (basisVec i) (gradField f φ l) x = _
    unfold gradField
    rw [dir_prod hU hc' (dir_cd hU hf _) hx, dir_prod hU hf' (dir_cd hU hc _) hx,
      dir_dir hU hf hx, dir_dir hU hc hx]
  let cross := fun a b => ∑ i, ∑ l, T i l * (dir (basisVec i) a x * dir (basisVec l) b x)
  have hcross : cross φ f = cross f φ := by
    unfold cross
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [hsym, mul_comm (dir (basisVec l) φ x)]
  calc
    _ = cross φ f - cross f φ + (φ x * trPair T (hess f x) - f x * trPair T (hess φ x)) := by
      simp only [pairD, cross, trPair, hprod, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp only [T]
      ring
    _ = _ := by rw [hcross, sub_self, zero_add]

private theorem switch_integral (hU : IsOpen U) (hW : Interior W U)
    (hu : ContDiffOn ℝ 2 u U) (hf : ContDiffOn ℝ 2 f U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W) (j : ℕ) :
    (∫ x in W, φ x * trPair (tensor (hess u x) j) (hess f x)) =
      ∫ x in W, f x * trPair (tensor (hess u x) j) (hess φ x) := by
  let A := fun l y => gradField φ f l y - gradField f φ l y
  have ha (l : Fin n) : ContDiffOn ℝ 1 (A l) U :=
    (gradField_cd hU hf (hc.contDiffOn.of_le one_le_two) l).sub
      (gradField_cd hU hc.contDiffOn (hf.of_le one_le_two) l)
  have has (l : Fin n) : tsupport (A l) ⊆ W := by
    refine (tsupport_sub (gradField φ f l) (gradField f φ l)).trans (union_subset ?_ ?_)
    · exact tsupport_mul_subset_left.trans hs
    · exact tsupport_mul_subset_right.trans ((dir_support _ _).trans hs)
  have hi {a b : FieldFn n} (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 2 b U) :
      IntegrableOn (fun x => a x * trPair (tensor (hess u x) j) (hess b x)) W volume := by
    apply hW.int
    exact ha.continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun l _ =>
        (tensor_cont hU hu j i l).mul (hess_entry_cont hU hb i l))
  rw [← sub_eq_zero, ← integral_sub (hi hc.contDiffOn hf) (hi hf hc.contDiffOn)]
  refine Eq.trans ?_ (pair_zero hU hW hu j A ha has)
  exact setIntegral_congr_fun hW.isOpen.measurableSet fun x hx =>
    (switch_pair hU hf hc.contDiffOn u j (hW.sub hx)).symm

private theorem path_formula (A B : Mat n) (ha : A.IsSymm) (hb : B.IsSymm) (j : ℕ) :
    minors (j+1) B - minors (j+1) A =
      ∫ t in Icc (0:ℝ) 1, trPair (tensor (segment A B t) j) (B - A) := by
  have hc : Continuous (fun t => trPair (tensor (segment A B t) j) (B - A)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      ((Hessian.Newton.smooth j i l).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => segment_deriv j A B ha.eq hb.eq t) (hc.intervalIntegrable 0 1)]
  simp [Hessian.TW2Bridge.minors_eq_sigma, Hessian.SmoothIBP.segment]

private def pathTerm (φ v w : FieldFn n) (j : ℕ) (x : Space n) (t : ℝ) :=
  φ x * trPair (tensor (Hessian.SmoothIBP.segment (hess w x) (hess v x) t) j)
    (hess v x - hess w x)

private theorem path_integrable (hU : IsOpen U) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) (j : ℕ) :
    Integrable (Function.uncurry (pathTerm φ v w j))
      ((volume.restrict W).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let S := closure W ×ˢ Icc (0:ℝ) 1
  have hh {f : FieldFn n} (hf : ContDiffOn ℝ 2 f U) :
      ContinuousOn (fun p : Space n × ℝ => hess f p.1) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i l => ((hess_entry_cont hU hf i l).comp
      continuous_fst.continuousOn (show MapsTo Prod.fst S U from
        fun _ hp => hW.inside hp.1)).domRestrict
  have hm : ContinuousOn (fun p : Space n × ℝ =>
      Hessian.SmoothIBP.segment (hess w p.1) (hess v p.1) p.2) S :=
    (hh hw).add (continuous_snd.continuousOn.smul ((hh hv).sub (hh hw)))
  have ht : ContinuousOn (Function.uncurry (pathTerm φ v w j)) S := by
    refine (hc.continuous.comp continuous_fst).continuousOn.mul
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_)
    exact ((Hessian.Newton.smooth j i l).continuous.comp_continuousOn hm).mul
      ((continuous_id.matrix_elem i l).comp_continuousOn ((hh hv).sub (hh hw)))
  rw [Measure.prod_restrict]
  exact (ht.integrableOn_compact (hW.compact.prod isCompact_Icc)).mono_set
    (Set.prod_mono subset_closure Subset.rfl)

private theorem path_identity (hU : IsOpen U) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hv : SmoothK k U v) (hw : SmoothK k U w) (j : ℕ) :
    (∫ x in W, φ x * F (j+1) v x) - (∫ x in W, φ x * F (j+1) w x) =
    ∫ t in Icc (0:ℝ) 1, ∫ x in W, pathTerm φ v w j x t := by
  have hi {f : FieldFn n} (hf : SmoothK k U f) :
      IntegrableOn (fun x => φ x * F (j+1) f x) W volume :=
    hW.int (hc.continuous.continuousOn.mul (continuous_F hU hf.1 _))
  rw [← integral_sub (hi hv) (hi hw),
    ← integral_integral_swap (path_integrable hU hW hc hv.1 hw.1 j)]
  apply setIntegral_congr_fun hW.isOpen.measurableSet
  intro x hx
  have hv' := ((Hessian.TW2Bridge.cone_iff _ _).mp (hv.2 x (hW.sub hx))).1
  have hw' := ((Hessian.TW2Bridge.cone_iff _ _).mp (hw.2 x (hW.sub hx))).1
  dsimp only [F,pathTerm]
  rw [← mul_sub, path_formula _ _ hw' hv', integral_const_mul]

private theorem path_switch (hU : IsOpen U) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hv : SmoothK k U v) (hw : SmoothK k U w) (j : ℕ) (t : ℝ) :
    (∫ x in W, pathTerm φ v w j x t) = ∫ x in W, (v x - w x) * trPair
      (tensor (hess (t • v + (1-t) • w) x) j) (hess φ x) := by
  have hv' : ContDiffOn ℝ 2 (t • v) U := contDiffOn_const.smul hv.1
  have hw' : ContDiffOn ℝ 2 ((1-t) • w) U := contDiffOn_const.smul hw.1
  refine Eq.trans ?_ (switch_integral hU hW (hv'.add hw') (hv.1.sub hw.1) hc hs j)
  apply setIntegral_congr_fun hW.isOpen.measurableSet
  intro x hx
  have he : Hessian.SmoothIBP.segment (hess w x) (hess v x) t =
      hess (t • v + (1-t) • w) x := by
    rw [hess_add hU hv' hw' (hW.sub hx), hess_smul hU hv.1 (hW.sub hx),
      hess_smul hU hw.1 (hW.sub hx), Hessian.SmoothIBP.segment, smul_sub, sub_smul, one_smul]
    abel
  dsimp only [pathTerm]
  rw [he, ← hess_sub hU hv.1 hw.1 (hW.sub hx)]
  rfl

private theorem path_bound (hU : IsOpen U) (hW : Interior W U) (hkn : k ≤ n)
    (hj : j < k) (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hv : SmoothK k U v) (hw : SmoothK k U w)
    {D : ℝ} (hd : ∀ x ∈ W, (∑ i, ∑ l, |hess φ x i l|) ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖∫ x in W, pathTerm φ v w j x t‖ ≤ ((n:ℝ)*D) * ∫ x in W, |v x-w x| * F j (v+w) x := by
  let a := t • v + (1-t) • w
  let b := (1-t) • v + t • w
  have ha : SmoothK k U a :=
    (hv.smul hU ht.1).add (hw.smul hU (sub_nonneg.mpr ht.2)) hU hkn
  have hb : SmoothK k U b :=
    (hv.smul hU (sub_nonneg.mpr ht.2)).add (hw.smul hU ht.1) hU hkn
  have he : a+b = v+w := by
    dsimp only [a,b]
    rw [sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hi : IntegrableOn (fun x => |v x-w x| * F j (v+w) x) W volume :=
    hW.int ((hv.1.continuousOn.sub hw.1.continuousOn).abs.mul
      (continuous_F hU (hv.add hw hU hkn).1 _))
  rw [path_switch hU hW hc hs hv hw, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ae_restrict_mem hW.isOpen.measurableSet] with x hx
  have hx' := hW.sub hx
  have hle := F_le_add hkn hj.le hU ha hb hx'
  rw [he] at hle
  have hn : 0 ≤ (n:ℝ)*F j (v+w) x :=
    mul_nonneg (Nat.cast_nonneg _) ((F_nonneg_smooth ha hx' hj.le).trans hle)
  have hpair : |trPair (tensor (hess a x) j) (hess φ x)| ≤ n * F j (v+w) x * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd x hx) hn)
    rw [trPair, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((tensor_entry_le hkn hj (ha.2 x hx') i l).trans
      (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hpair (abs_nonneg (v x - w x))).trans_eq (by ring)

/-- The test-dependent constant is uniform over all pairs of smooth inputs. -/
theorem smooth_comparison (hk : 2 ≤ k) (hkn : k ≤ n) {U W : Set (Space n)}
    (hU : IsOpen U) (hW : Interior W U) {φ : FieldFn n}
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : FieldFn n, SmoothK k U v → SmoothK k U w →
      |(∫ x in W, φ x * F k v x) - (∫ x in W, φ x * F k w x)| ≤
        C * ∫ x in W, |v x - w x| * F (k-1) (v+w) x := by
  have ht : ContinuousOn (fun x => ∑ i, ∑ l, |hess φ x i l|) (closure W) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      ((hess_entry_cont isOpen_univ hc.contDiffOn i l).mono (subset_univ _)).abs
  obtain ⟨D,hD⟩ := hW.compact.bddAbove_image ht
  have hd (x) (hx : x ∈ W) : (∑ i, ∑ l, |hess φ x i l|) ≤ |D| :=
    (hD ⟨x,subset_closure hx,rfl⟩).trans (le_abs_self _)
  refine ⟨n * |D|, by positivity, fun v w hv hw => ?_⟩
  have he := path_identity hU hW hc hv hw (k-1)
  rw [Nat.sub_add_cancel (by omega)] at he
  rw [he, ← Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Icc (0:ℝ) 1) isCompact_Icc.measure_lt_top
    (fun t ht => path_bound hU hW hkn (show k-1 < k by omega) hc hs hv hw hd ht)
  simpa [Measure.real] using h

private theorem path_lower (hU : IsOpen U) (hW : Interior W U) (hkn : k ≤ n)
    (hj : j < k) (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hv : SmoothK k U v) (hw : SmoothK k U w) (hle : ∀ x ∈ W, w x ≤ v x)
    {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x ∈ W, ∀ A : Mat n, Cone k A →
      -(C * minors j A) ≤ trPair (tensor A j) (hess φ x))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (-C) * (∫ x in W, |v x-w x| * F j (v+w) x) ≤ ∫ x in W, pathTerm φ v w j x t := by
  let a := t • v + (1-t) • w
  let b := (1-t) • v + t • w
  have ha : SmoothK k U a :=
    (hv.smul hU ht.1).add (hw.smul hU (sub_nonneg.mpr ht.2)) hU hkn
  have hb : SmoothK k U b :=
    (hv.smul hU (sub_nonneg.mpr ht.2)).add (hw.smul hU ht.1) hU hkn
  have he : a+b = v+w := by
    dsimp only [a,b]
    rw [sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hi : IntegrableOn (fun x => |v x-w x| * F j (v+w) x) W volume :=
    hW.int ((hv.1.continuousOn.sub hw.1.continuousOn).abs.mul
      (continuous_F hU (hv.add hw hU hkn).1 _))
  have hi' : IntegrableOn (fun x => (v x-w x) * trPair
      (tensor (hess a x) j) (hess φ x)) W volume :=
    hW.int ((hv.1.continuousOn.sub hw.1.continuousOn).mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun l _ =>
        (tensor_cont hU ha.1 j i l).mul (hess_entry_cont hU hc.contDiffOn i l)))
  rw [path_switch hU hW hc hs hv hw, ← integral_const_mul]
  apply setIntegral_mono_on (hi.const_mul _) hi' hW.isOpen.measurableSet
  intro x hx
  have hm := F_le_add hkn hj.le hU ha hb (hW.sub hx)
  rw [he] at hm
  have h := (neg_le_neg (mul_le_mul_of_nonneg_left hm hC)).trans
    (hp x hx _ (ha.2 x (hW.sub hx)))
  have hd := sub_nonneg.mpr (hle x hx)
  rw [abs_of_nonneg hd, mul_left_comm, neg_mul]
  exact mul_le_mul_of_nonneg_left h hd

/-- For ordered inputs only a lower bound on the pairing of the test Hessian
with the Newton tensor is needed. -/
theorem smooth_ordered_comparison (hk : 1 ≤ k) (hkn : k ≤ n)
    (hU : IsOpen U) (hW : Interior W U) (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hv : SmoothK k U v) (hw : SmoothK k U w) (hle : ∀ x ∈ W, w x ≤ v x)
    {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x ∈ W, ∀ A : Mat n, Cone k A →
      -(C * minors (k-1) A) ≤ trPair (tensor A (k-1)) (hess φ x)) :
    (∫ x in W, φ x * F k w x) ≤ (∫ x in W, φ x * F k v x) +
      C * ∫ x in W, |v x-w x| * F (k-1) (v+w) x := by
  have he := path_identity hU hW hc hv hw (k-1)
  rw [Nat.sub_add_cancel hk] at he
  have hi := (path_integrable hU hW hc hv.1 hw.1 (k-1)).integral_prod_right
  have h := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    hi measurableSet_Icc (fun t ht =>
      path_lower hU hW hkn (show k-1 < k by omega) hc hs hv hw hle hC hp ht)
  simp [Measure.real, Function.uncurry] at h
  linarith only [h, he]

end TW2
