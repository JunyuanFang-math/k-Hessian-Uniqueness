import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

open Polynomial Set Filter Topology Metric
open scoped NNReal

namespace Hessian.RootPath

variable {d : ℕ} {c : ℂ} {p : ℝ → Polynomial ℂ}

/-- Values at the first d+1 integers already control every coefficient. -/
private theorem coefficients (hd : ∀ t, (p t).natDegree = d)
    (he : ∀ z : ℂ, Continuous (fun t => (p t).eval z)) (l : ℕ) :
    Continuous (fun t => (p t).coeff l) := by
  let s := Finset.range (d + 1)
  let v := fun i : ℕ => (i : ℂ)
  have hv : Set.InjOn v (s : Set ℕ) := Nat.cast_injective.injOn
  have hi (t : ℝ) : (p t).coeff l = ∑ i ∈ s,
      (p t).eval (v i) * (Lagrange.basis s v i).coeff l := by
    have hdeg : (p t).degree < s.card := degree_le_natDegree.trans_lt (by
      rw [hd]
      rw [show s.card = d + 1 from Finset.card_range _, Nat.cast_lt]
      exact Nat.lt_succ_self d)
    conv_lhs => rw [Lagrange.eq_interpolate hv hdeg]
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  simp_rw [hi]
  exact continuous_finsetSum _ fun i _ => (he (v i)).mul continuous_const

private theorem joint (hd : ∀ t, (p t).natDegree = d)
    (he : ∀ z : ℂ, Continuous (fun t => (p t).eval z)) :
    Continuous (fun x : ℝ × ℂ => (p x.1).eval x.2) := by
  simp_rw [eval_eq_sum_range, hd]
  exact continuous_finsetSum _ fun i _ =>
    ((coefficients hd he i).comp continuous_fst).mul (continuous_snd.pow i)

private theorem lower {z : ℂ} (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, w.im < 0) :
    z.im ^ s.card ≤ ‖(s.map fun w => z - w).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    refine mul_le_mul ?_ (ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)))
      (pow_nonneg hz _) (norm_nonneg _)
    have ha := hs a (Multiset.mem_cons_self _ _)
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (z - a)))
    rw [Complex.sub_im]
    linarith

private def Good (p : ℝ → Polynomial ℂ) : Set ℝ :=
  {t | ∀ z : ℂ, 0 ≤ z.im → (p t).eval z ≠ 0}

private theorem good_closed
    (hd : ∀ t, (p t).natDegree = d) (hl : ∀ t, (p t).leadingCoeff = c) (hc : c ≠ 0)
    (he : ∀ z : ℂ, Continuous (fun t => (p t).eval z))
    (hn : ∀ t (z : ℂ), z.im = 0 → (p t).eval z ≠ 0) :
    IsClosed (Good p) := by
  refine isClosed_of_closure_subset ?_
  intro t ht z hz
  rcases hz.eq_or_lt with hz | hz
  · exact hn t z hz.symm
  have h : Good p ⊆ {s : ℝ | ‖c‖ * z.im ^ d ≤ ‖(p s).eval z‖} := by
    intro s hs
    change ‖c‖ * z.im ^ d ≤ ‖(p s).eval z‖
    have hsp := IsAlgClosed.splits (p s)
    rw [hsp.eval_eq_prod_roots, norm_mul, hl, ← hd s, hsp.natDegree_eq_card_roots]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine lower hz.le _ ?_
    intro w hw
    exact lt_of_not_ge (fun hw' => hs w hw' (isRoot_of_mem_roots hw))
  have hu : ‖c‖ * z.im ^ d ≤ ‖(p t).eval z‖ :=
    closure_minimal h (isClosed_le continuous_const (he z).norm) ht
  exact norm_pos_iff.mp ((mul_pos (norm_pos_iff.mpr hc) (pow_pos hz _)).trans_le hu)

private theorem good_open
    (hd : ∀ t, (p t).natDegree = d) (hl : ∀ t, (p t).leadingCoeff = c) (hc : c ≠ 0)
    (he : ∀ z : ℂ, Continuous (fun t => (p t).eval z)) : IsOpen (Good p) := by
  let R : ℝ → ℝ≥0 := fun t =>
    (∑ i ∈ Finset.range d, ‖(p t).coeff i‖₊) / ‖c‖₊ + 1
  have hR : Continuous R :=
    ((continuous_finsetSum _ (fun i _ => (coefficients hd he i).nnNorm)).div_const _).add
      continuous_const
  have hb (s : ℝ) : (p s).cauchyBound ≤ R s := by
    unfold R cauchyBound
    rw [hd, hl]
    refine add_le_add_left (div_le_div_of_nonneg_right ?_ zero_le) _
    exact Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := fun j => ‖(p s).coeff j‖₊) (fun _ _ => zero_le) hi
  refine isOpen_iff_mem_nhds.mpr ?_
  intro t ht
  let r : ℝ := R t + (1 : ℝ)
  let K := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : Set (ℝ × K) := {x | (p x.1).eval x.2.val = 0}
  have hB : IsClosed B := isClosed_eq
    ((joint hd he).comp (continuous_fst.prodMk continuous_snd.subtype_val)) continuous_const
  have ht' : t ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨w, hw, hw'⟩
    apply ht w.2.val w.2.property.2
    change (p w.1).eval w.2.val = 0 at hw
    rwa [hw'] at hw
  have hr : {s : ℝ | (R s : ℝ) < r} ∈ 𝓝 t :=
    (isOpen_lt (NNReal.continuous_coe.comp hR) continuous_const).mem_nhds
      (show (R t : ℝ) < r from lt_add_one _)
  filter_upwards [(isClosedMap_fst_of_compactSpace B hB).isOpen_compl.mem_nhds ht', hr]
    with s hs hsr
  intro z hz hz0
  have hp : p s ≠ 0 := leadingCoeff_ne_zero.mp (by rwa [hl])
  have hzR : ‖z‖₊ < R s := (IsRoot.norm_lt_cauchyBound hp hz0).trans_le (hb s)
  have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr
    ((NNReal.coe_lt_coe.mpr hzR).trans hsr).le, hz⟩
  exact hs ⟨(s, ⟨z, hzK⟩), hz0, rfl⟩

/-- Along a continuous family of fixed degree and leading coefficient,
the roots stay in the open lower half-plane if none crosses the real axis. -/
theorem upper
    (hd : ∀ t, (p t).natDegree = d) (hl : ∀ t, (p t).leadingCoeff = c) (hc : c ≠ 0)
    (he : ∀ z : ℂ, Continuous (fun t => (p t).eval z))
    (hn : ∀ t (z : ℂ), z.im = 0 → (p t).eval z ≠ 0)
    (h0 : ∀ z : ℂ, 0 ≤ z.im → (p 0).eval z ≠ 0) :
    ∀ z : ℂ, 0 ≤ z.im → (p 1).eval z ≠ 0 := by
  have h : IsClopen (Good p) := ⟨good_closed hd hl hc he hn, good_open hd hl hc he⟩
  change (1 : ℝ) ∈ Good p
  rw [h.eq_univ ⟨0, h0⟩]
  exact mem_univ _

end Hessian.RootPath
