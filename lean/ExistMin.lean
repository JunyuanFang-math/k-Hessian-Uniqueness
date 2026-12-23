import ExistModel

/-! A sequence minimizing the integral of the negative of a continuous
subsolution. Replacing its members on one open patch preserves its local
L¹ limit. The patched equations therefore identify the Hessian measure. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)}

/-- Continuous subsolutions above the fixed lower barrier. -/
def competitors (k : ℕ) (ν : Measure Ω) (b : Ω → ℝ) : Set (Ω → ℝ) :=
  {w | Continuous w ∧ Phi k (liftField w) ∧ b ≤ w ∧ w ≤ 0 ∧
    ν ≤ hessianMeasure k (liftField w)}

namespace FixedDomain

variable {ν : Measure Ω} {b : Ω → ℝ} {w p : Ω → ℝ}

def cost (w : Ω → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-w x) ∂dx Ω

theorem cost_mono (h : w ≤ p) : cost p ≤ cost w :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_neg (h x))

theorem cost_finite [IsFiniteMeasure (dx Ω)] (hb : ∃ C : ℝ, ∀ x, -C ≤ b x) :
    cost b ≠ ∞ := by
  obtain ⟨C,hC⟩ := hb
  have h : cost b ≤ ∫⁻ _ : Ω, ENNReal.ofReal C ∂dx Ω :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le.mp (hC x))
  rw [lintegral_const] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

theorem minimizing_sequence (hw : b ∈ competitors k ν b) :
    ∃ w : ℕ → Ω → ℝ, (∀ i, w i ∈ competitors k ν b) ∧
      Tendsto (fun i => cost (w i)) atTop (𝓝 (sInf (cost '' competitors k ν b))) := by
  obtain ⟨a,_,ht,ha⟩ := exists_seq_tendsto_sInf
    (show (cost '' competitors k ν b).Nonempty from ⟨cost b, b, hw, rfl⟩)
    (OrderBot.bddBelow _)
  choose w hw he using ha
  exact ⟨w,hw,ht.congr fun i => (he i).symm⟩

theorem cost_difference (hp : p ∈ competitors k ν b) (h : w ≤ p) (hb : cost b ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal |p x - w x| ∂dx Ω) = cost w - cost p := by
  have hfin : cost p ≠ ∞ := ne_top_of_le_ne_top hb (cost_mono hp.2.2.1)
  have hle : (fun x => ENNReal.ofReal (-p x)) ≤ᵐ[dx Ω] (fun x => ENNReal.ofReal (-w x)) :=
    Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (neg_le_neg (h x))
  refine Eq.trans ?_ (lintegral_sub hp.1.neg.measurable.ennreal_ofReal hfin hle)
  apply lintegral_congr
  intro x
  rw [abs_of_nonneg (sub_nonneg.mpr (h x)), ← ENNReal.ofReal_sub _ (neg_nonneg.mpr
    (show p x ≤ 0 from hp.2.2.2.1 x)), neg_sub_neg]

theorem local_bound (hw : w ∈ competitors k ν b) (K : Set Ω) :
    (∫⁻ x in K, ENNReal.ofReal |(liftField w x).toReal| ∂dx Ω) ≤ cost b := by
  refine (setLIntegral_le_lintegral _ _).trans (le_trans ?_ (cost_mono hw.2.2.1))
  apply lintegral_mono
  intro x
  simp only [liftField,EReal.toReal_coe,abs_of_nonpos (show w x ≤ 0 from hw.2.2.2.1 x), le_refl]

variable {s t : ℕ → Ω → ℝ} {v : FieldOn Ω}

/-- Raising a competitor changes its integral by exactly its L¹ distance.
That distance tends to zero along a minimizing sequence. -/
theorem improved_limit (hb : b ∈ competitors k ν b) (hfin : cost b ≠ ∞)
    (hs : ∀ i, s i ∈ competitors k ν b) (ht : ∀ i, t i ∈ competitors k ν b)
    (hle : ∀ i, s i ≤ t i)
    (hm : Tendsto (fun i => cost (s i)) atTop (𝓝 (sInf (cost '' competitors k ν b))))
    (hl : LocalL1 (dx Ω) (fun i => liftField (s i)) v) :
    LocalL1 (dx Ω) (fun i => liftField (t i)) v := by
  let m := sInf (cost '' competitors k ν b)
  have hmf : m ≠ ∞ := ne_top_of_le_ne_top hfin (sInf_le ⟨b,hb,rfl⟩)
  have hd := ENNReal.Tendsto.sub hm (tendsto_const_nhds (x := m)) (Or.inr hmf)
  change Tendsto (fun i => cost (s i) - m) atTop (𝓝 (m - m)) at hd
  rw [tsub_self] at hd
  intro K hK
  have htop := hd.add (hl K hK)
  rw [zero_add] at htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun _ => zero_le) ?_
  intro i
  have hgap : (∫⁻ x in K, ENNReal.ofReal |t i x - s i x| ∂dx Ω) ≤ cost (s i) - m := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [cost_difference (ht i) (hle i) hfin]
    have hmt : m ≤ cost (t i) := sInf_le ⟨t i,ht i,rfl⟩
    exact tsub_le_tsub_left hmt _
  refine le_trans ?_ (add_le_add hgap le_rfl)
  have hmeas : Measurable (fun x => ENNReal.ofReal |t i x - s i x|) :=
    ((ht i).1.sub (hs i).1).abs.measurable.ennreal_ofReal
  rw [← lintegral_add_left hmeas]
  apply lintegral_mono
  intro x
  simp only [liftField,EReal.toReal_coe]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

theorem limit_bounds (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hb : b ∈ competitors k ν b) (hs : ∀ i, s i ∈ competitors k ν b)
    (hv : Phi k v) (hl : LocalL1 (dx Ω) (fun i => liftField (s i)) v) :
    liftField b ≤ v ∧ v ≤ 0 := by
  let _ := ho.locallyCompactSpace
  have h : ∀ᵐ x ∂dx Ω, liftField b x ≤ v x ∧ v x ≤ 0 := by
    obtain ⟨K,hK,hcov⟩ := isSigmaCompact_univ (X := Ω)
    rw [← Measure.restrict_univ (μ := dx Ω),← hcov,ae_restrict_iUnion_iff]
    intro j
    let g (x : Ω) := ENNReal.ofReal (max (b x - (v x).toReal) (v x).toReal)
    have hgm : Measurable g :=
      ((hb.1.measurable.sub hv.upper.measurable.ereal_toReal).max
        hv.upper.measurable.ereal_toReal).ennreal_ofReal
    have hzero : (∫⁻ x in K j, g x ∂dx Ω) ≤ 0 := by
      apply ge_of_tendsto (hl _ (hK j))
      refine Eventually.of_forall fun i => lintegral_mono fun x => ?_
      simp only [g, liftField, EReal.toReal_coe]
      apply ENNReal.ofReal_le_ofReal
      apply max_le
      · exact (sub_le_sub_right ((hs i).2.2.1 x) _).trans (le_abs_self _)
      · have hx : s i x ≤ 0 := (hs i).2.2.2.1 x
        linarith [neg_le_abs (s i x - (v x).toReal)]
    have he := (lintegral_eq_zero_iff hgm).mp (nonpos_iff_eq_zero.mp hzero)
    filter_upwards [he,ae_restrict_of_ae (hessian_graph hk hkn ho hv).finiteAE] with x hx hfin
    have hm := max_le_iff.mp (ENNReal.ofReal_eq_zero.mp hx)
    rw [← EReal.coe_toReal (hv.noTop x) hfin]
    exact ⟨EReal.coe_le_coe_iff.mpr (sub_nonpos.mp hm.1),EReal.coe_nonpos.mpr hm.2⟩
  exact ⟨Approx.representatives hk ho hb.2.1 hv (h.mono fun _ hx => hx.1),
    Approx.representatives hk ho hv (Locality.zero_admissible ho) (h.mono fun _ hx => hx.2)⟩

end FixedDomain

open FixedDomain

/-- A bounded continuous lower barrier and a local replacement on a
neighborhood of each point suffice for a bounded zero-trace solution. -/
theorem minimal_solution (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (ν : Measure Ω) [IsFiniteMeasure ν] (b : Ω → ℝ) (hb : Continuous b)
    (hbk : Phi k (liftField b)) (hbz : ZeroTrace (liftField b))
    (hb0 : ∀ x, b x ≤ 0) (hbB : ∃ C : ℝ, ∀ x, -C ≤ b x)
    (hbf : ν ≤ hessianMeasure k (liftField b))
    (hrep : ∀ x : Ω, ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧
      ∀ w ∈ competitors k ν b, ∃ p ∈ competitors k ν b, w ≤ p ∧
        (hessianMeasure k (liftField p)).restrict R = ν.restrict R) :
    ∃ v : FieldOn Ω, Phi k v ∧ ZeroTrace v ∧
      (∃ C : ℝ, ∀ x, (↑(-C) : EReal) ≤ v x ∧ v x ≤ ↑C) ∧ hessianMeasure k v = ν := by
  let _ := ho.1.locallyCompactSpace
  let _ := volume_finite ho
  have hbar : b ∈ competitors k ν b := ⟨hb,hbk,le_rfl,hb0,hbf⟩
  have hfin := cost_finite hbB
  obtain ⟨w,hw,hm⟩ := minimizing_sequence hbar
  obtain ⟨φ,hφ,v,hv,hl⟩ := local_compactness hk hkn ho.1
    (s := fun i => liftField (w i)) (fun i => (hw i).2.1)
    (fun K _ => ⟨cost b,hfin,fun i => local_bound (hw i) K⟩)
  have hs (i : ℕ) : w (φ i) ∈ competitors k ν b := hw _
  obtain ⟨hv₁,hv₂⟩ := limit_bounds hk hkn ho.1 hbar hs hv hl
  refine ⟨v,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le hbz tendsto_const_nhds hv₁ hv₂,?_,?_⟩
  · obtain ⟨C,hC⟩ := hbB
    refine ⟨|C|,fun x => ⟨?_,?_⟩⟩
    · exact (EReal.coe_le_coe_iff.mpr ((neg_le_neg (le_abs_self C)).trans (hC x))).trans (hv₁ x)
    · exact (hv₂ x).trans (EReal.coe_nonneg.mpr (abs_nonneg C))
  apply cover_eq
  intro x
  obtain ⟨R,hx,hr,hreplace⟩ := hrep x
  choose t ht hle he using fun i => hreplace _ (hs i)
  have htlim := improved_limit hbar hfin hs ht hle (hm.comp hφ.tendsto_atTop) hl
  have C := (local_laws hk hkn ho.1).1.calculus ho.1
  have hwk := C.continuity (fun i => (ht i).2.1) hv htlim
  exact ⟨R,hx,hr,identify (C.graph hv).radon (Locality.radon_of_compact ν) hwk hr he⟩

end Hessian.Verified
