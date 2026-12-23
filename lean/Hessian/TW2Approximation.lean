import Hessian.TW2Operators
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Local decreasing approximation in Lemma 2.4

The reverse implication is independent of any smoothing theorem.
The forward implication only needs a regularizer for functions bounded below.
-/
noncomputable section
open Filter Set MeasureTheory Topology Metric
open scoped ContDiff
namespace TW2
variable {n : ℕ} {U V : Set (Space n)} {M : Mean (Space n) → Prop} {u : Space n → EReal}

structure Interior (V U : Set (Space n)) : Prop where
  isOpen : IsOpen V
  compact : IsCompact (closure V)
  inside : closure V ⊆ U

lemma Interior.sub (h : Interior V U) : V ⊆ U := subset_closure.trans h.inside

lemma inside_window (hU : IsOpen U) {K : Set (Space n)} (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ V, Interior V U ∧ K ⊆ V := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hk hU hs
  have hc := closure_minimal (interior_subset (s := L)) hL.isClosed
  exact ⟨interior L, ⟨isOpen_interior, hL.of_isClosed_subset isClosed_closure hc,
    hc.trans hLU⟩, hKL⟩

def Approx (M : Mean (Space n) → Prop) (V : Set (Space n)) (u : Space n → EReal) :=
  ∃ v : ℕ → Space n → ℝ,
    (∀ j, ContDiffOn ℝ 2 (v j) V ∧ Admissible M V (fun x => ↑(v j x))) ∧
    (∀ x ∈ V, Antitone fun j => v j x) ∧
    ∀ x ∈ V, Tendsto (fun j => (v j x : EReal)) atTop (𝓝 (u x))

lemma admissible_local (hU : IsOpen U) (h : ∀ V, Interior V U → Admissible M V u) :
    Admissible M U u := by
  refine ⟨fun x hx => ?_, fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨V,hV,hs⟩ := inside_window hU isCompact_singleton (singleton_subset_iff.mpr hx)
    exact (h V hV).finiteAbove x (hs rfl)
  · intro x hx b hb
    obtain ⟨V,hV,hs⟩ := inside_window hU isCompact_singleton (singleton_subset_iff.mpr hx)
    have he := ((h V hV).trunc a).usc x (hs rfl) b hb
    rw [nhdsWithin_eq_nhds.mpr (hV.isOpen.mem_nhds (hs rfl))] at he
    exact he.filter_mono nhdsWithin_le_nhds
  · intro t ht hs
    obtain ⟨V,hV,hsub⟩ := inside_window hU t.compact hs
    exact ((h V hV).trunc a).avg t ht hsub

theorem lemma2_4_reverse (hU : IsOpen U) (h : ∀ V, Interior V U → Approx M V u) :
    Admissible M U u := by
  apply admissible_local hU
  intro V hV
  obtain ⟨v, hv, dec, lim⟩ := h V hV
  exact decreasing_limit (v := fun j x => ↑(v j x)) (fun j => (hv j).2)
    (fun x hx _ _ hle => EReal.coe_le_coe_iff.mpr (dec x hx hle)) lim

/-- Smoothing data for a fixed window. Order is required jointly in the
truncation level and radius. The radius limit is only for a fixed level. -/
structure Regularizer (M : Mean (Space n) → Prop) (V : Set (Space n)) (u : Space n → EReal) where
  δ : ℝ
  pos : 0 < δ
  R : ℝ → ℝ → Space n → ℝ
  smooth : ∀ a r, r ∈ Ioo 0 δ → ContDiffOn ℝ ∞ (R a r) V
  valid : ∀ a r, r ∈ Ioo 0 δ → Admissible M V (fun x => ↑(R a r x))
  order : ∀ x ∈ V, ∀ a b r s, r ∈ Ioo 0 δ → s ∈ Ioo 0 δ → a ≤ b → r ≤ s → R a r x ≤ R b s x
  limit : ∀ x ∈ V, ∀ a, Tendsto (fun r => R a r x) (𝓝[>] 0) (𝓝 (cut a u x))

lemma Regularizer.approx (R : Regularizer M V u) (fin : ∀ x ∈ V, u x ≠ ⊤) :
    Approx M V u := by
  obtain ⟨r,hr,hrδ,hr0⟩ := exists_seq_strictAnti_tendsto' R.pos
  have hlim : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall fun j => (hrδ j).1⟩
  refine ⟨fun j => R.R (-(j : ℝ)) (r j), fun j => ⟨(R.smooth _ _ (hrδ j)).of_le
    (by simp), R.valid _ _ (hrδ j)⟩, ?_, ?_⟩
  · intro x hx i j hij
    exact R.order x hx _ _ _ _ (hrδ j) (hrδ i) (neg_le_neg (Nat.cast_le.mpr hij))
      (hr.antitone hij)
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro b hb
    refine Eventually.of_forall fun j => hb.trans_le ?_
    have hcut : u x ≤ (cut (-(j : ℝ)) u x : EReal) := by
      rw [cut_eq (fin x hx)]
      exact le_max_right _ _
    refine hcut.trans (EReal.coe_le_coe_iff.mpr (le_of_tendsto (R.limit x hx _) ?_))
    filter_upwards [(nhdsGT_basis 0).mem_of_mem (hrδ j).1] with s hs
    exact R.order x hx _ _ _ _ ⟨hs.1, hs.2.trans (hrδ j).2⟩ (hrδ j) le_rfl hs.2.le
  · intro b hb
    obtain ⟨a, ha, hab⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    have ha' : (cut a u x : EReal) < b := by rw [cut_eq (fin x hx), max_eq_left ha.le]; exact hab
    have h := EReal.tendsto_coe.mpr ((R.limit x hx a).comp hlim)
    obtain ⟨N,hN⟩ := exists_nat_ge (-a)
    filter_upwards [h.eventually (gt_mem_nhds ha'), eventually_ge_atTop N] with j hj hjN
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (R.order x hx _ a _ _ (hrδ j) (hrδ j)
      (by linarith [(Nat.cast_le.mpr hjN : (N : ℝ) ≤ j)]) le_rfl)) hj

theorem lemma2_4 (hU : IsOpen U)
    (reg : Admissible M U u → ∀ V, Interior V U → Nonempty (Regularizer M V u)) :
    Admissible M U u ↔ ∀ V, Interior V U → Approx M V u := by
  refine ⟨fun hu V hV => ?_, lemma2_4_reverse hU⟩
  exact (reg hu V hV).some.approx (fun x hx => hu.finiteAbove x (hV.sub hx))

end TW2
