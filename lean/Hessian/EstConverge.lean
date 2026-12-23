import Hessian.EstPass
import Hessian.EstShift

/-! The mixed difference is unchanged by a common vertical translation. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2

private theorem shift_gap {n : ℕ} (j : ℕ) (u v : FieldFn n) (a : ℝ) :
    mixGap j (fun x => u x - a) (fun x => v x - a) = mixGap j u v := by
  have he : (fun x => u x - a) + (fun x => v x - a) =
      fun x => (u+v) x - (a+a) := by
    funext x
    simp only [Pi.add_apply]
    abel
  funext x
  simp only [mixGap, sub_sub_sub_cancel_right, F, he, hess_shift]

/-- A uniform local upper bound allows the mixed difference estimate to
be applied without imposing any sign condition on the original sequence. -/
theorem gap_converges {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {U V : Set (Space n)}
    (hU : IsOpen U) (hV : Interior V U) (w : ℕ → FieldFn n)
    (hw : ∀ᶠ i in atTop, SmoothK k U (w i) ∧ IntegrableOn (w i) U volume)
    (hb : ∃ M : ℝ, ∀ᶠ i in atTop, size U (w i) ≤ M)
    (hd : Tendsto (fun z : ℕ × ℕ => ∫ x in U, |w z.1 x - w z.2 x|) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => ∫ x in V, mixGap (k-1) (w z.1) (w z.2) x) atTop (𝓝 0) := by
  obtain ⟨W,hW,hVW⟩ := inside_window hU hV.compact hV.inside
  obtain ⟨C,hC,hup⟩ := interior_upper hk hU hW
  obtain ⟨M,hM⟩ := hb
  let a := C * M
  let v := fun i x => w i x - a
  have hv : ∀ᶠ i in atTop, Input k W (v i) ∧ size W (v i) ≤ M + volume.real W * |a| := by
    filter_upwards [hw,hM] with i hi hiM
    have ha (x) (hx : x ∈ W) : w i x ≤ a :=
      (hup _ hi.1 hi.2 x hx).trans (mul_le_mul_of_nonneg_left hiM hC)
    obtain ⟨h₁,h₂⟩ := input_shift hW hi.1 hi.2 a ha
    exact ⟨h₁,h₂.trans (add_le_add hiM le_rfl)⟩
  have hd' : Tendsto (fun z : ℕ × ℕ => ∫ x in W, |v z.1 x - v z.2 x|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp hw
    filter_upwards [eventually_ge_atTop (N,N)] with z hz
    simp only [v, sub_sub_sub_cancel_right]
    exact setIntegral_mono_set ((hN _ hz.1).2.sub (hN _ hz.2).2).abs
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hW.sub hx)
  have hV' : Interior V W := ⟨hV.isOpen,hV.compact,hVW⟩
  have ht := mixGap_tendsto hkn (gap_step hkn) hW.isOpen hv hd' (j := k-1) (by omega) hV'
  simpa only [v, shift_gap] using ht

end TW2
