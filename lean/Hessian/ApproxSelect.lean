import Hessian.ApproxBarrier

/-! A common decreasing subsequence on a compact patch, including its poles. -/

open Filter Topology Set
noncomputable section
namespace Hessian.Approx

/-- A local eventual upper bound below each strict continuous majorant
allows the same subsequence to be chosen at every point of the patch. -/
theorem select_decreasing {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} (_hu : Phi k u)
    {K : Set Ω} (hc : IsCompact K) {v : ℕ → Point n → ℝ}
    (hv : ∀ i, Continuous (v i)) (hab : ∀ i, ∀ x ∈ K, u x < ↑(v i x.val))
    (hupper : ∀ x ∈ K, ∀ b : ℝ, u x < ↑b →
      ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ W ∩ K, v i y.val < b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ x ∈ K, Antitone (fun j => v (φ j) x.val)) ∧
      ∀ x ∈ K, Tendsto (fun j => (↑(v (φ j) x.val) : EReal)) atTop (𝓝 (u x)) := by
  have hstep (i : ℕ) : ∀ᶠ j in atTop, ∀ y ∈ K, v j y.val < v i y.val := by
    apply hc.induction_on (p := fun S => ∀ᶠ j in atTop, ∀ y ∈ S, v j y.val < v i y.val)
    · simp
    · exact fun _ _ h hs => hs.mono fun _ hj y hy => hj y (h hy)
    · intro _ _ h₁ h₂
      filter_upwards [h₁,h₂] with j hj₁ hj₂ y hy
      exact hy.elim (hj₁ y) (hj₂ y)
    · intro x hx
      obtain ⟨b,hb,hbi⟩ := EReal.lt_iff_exists_real_btwn.mp (hab i x hx)
      obtain ⟨W,hW,hw⟩ := hupper x hx b hb
      let V := {y : Ω | b < v i y.val}
      have hV : V ∈ 𝓝 x :=
        ((hv i).comp continuous_subtype_val).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hbi))
      refine ⟨(W ∩ V) ∩ K, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_, inter_mem hW hV, Subset.rfl⟩, ?_⟩
      filter_upwards [hw] with j hj y hy
      exact (hj y ⟨hy.1.1,hy.2⟩).trans hy.1.2
  choose nextIdx hnext using fun i => ((eventually_gt_atTop i).and (hstep i)).exists
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ a => nextIdx a)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j => (hnext (φ j)).1
  refine ⟨φ,hφ,fun x hx => antitone_nat_of_succ_le fun j => ((hnext (φ j)).2 x hx).le,?_⟩
  intro x hx
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun j => ha.trans (hab (φ j) x hx),?_⟩
  intro a ha
  obtain ⟨b,hb,hba⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨W,hW,hw⟩ := hupper x hx b hb
  filter_upwards [hφ.tendsto_atTop.eventually hw] with j hj
  exact (EReal.coe_lt_coe_iff.mpr (hj x ⟨mem_of_mem_nhds hW,hx⟩)).trans hba

end Hessian.Approx
