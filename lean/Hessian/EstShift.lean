import Hessian.EstUpper
import Hessian.EstTests

/-! Subtracting a common upper bound reduces the smooth test criterion to
nonpositive input functions on a smaller interior domain. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2

def InputTests (n k : ℕ) : Prop :=
  ∀ {U V : Set (Space n)}, IsOpen U → Interior V U →
    ∀ (w : ℕ → FieldFn n) (M : ℝ),
      (∀ᶠ i in atTop, Input k U (w i) ∧ size U (w i) ≤ M) →
      Tendsto (fun z : ℕ × ℕ => ∫ x in U, |w z.1 x - w z.2 x|) atTop (𝓝 0) →
      ∀ φ : FieldFn n, ContDiff ℝ 2 φ → tsupport φ ⊆ V →
        CauchySeq (fun i => ∫ x in V, φ x * F k (w i) x)

variable {n k : ℕ} {U W : Set (Space n)} {u : FieldFn n}

theorem hess_shift (u : FieldFn n) (a : ℝ) : hess (fun y => u y - a) = hess u := by
  have h : fderiv ℝ (fun y => u y - a) = fderiv ℝ u := funext fun _ => fderiv_sub_const _
  unfold hess
  rw [h]

theorem input_shift (hW : Interior W U) (hu : SmoothK k U u)
    (hi : IntegrableOn u U volume) (a : ℝ) (ha : ∀ x ∈ W, u x ≤ a) :
    Input k W (fun y => u y - a) ∧
    size W (fun y => u y - a) ≤ size U u + volume.real W * |a| := by
  have hw : IntegrableOn u W volume := hi.mono_set hW.sub
  have hc : IntegrableOn (fun _ => a) W volume := hW.int continuousOn_const
  have hsub : IntegrableOn (fun y => u y - a) W volume := hw.sub hc
  refine ⟨⟨⟨(hu.1.mono hW.sub).sub contDiffOn_const, ?_⟩,
    fun x hx => sub_nonpos.mpr (ha x hx), hsub⟩, ?_⟩
  · intro x hx
    rw [hess_shift]
    exact hu.2 x (hW.sub hx)
  · calc
      _ ≤ ∫ y in W, |u y| + |a| :=
        integral_mono hsub.abs (hw.abs.add hc.abs) (fun y => abs_sub _ _)
      _ = size W u + volume.real W * |a| := by
        rw [integral_add hw.abs hc.abs, setIntegral_const, smul_eq_mul]
        rfl
      _ ≤ _ := add_le_add (setIntegral_mono_set hi.abs
        (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hx => hW.sub hx)) le_rfl

theorem smooth_tests_of_input (hk : 1 ≤ k) (h : InputTests n k) :
    Hessian.SmoothTests n k := by
  intro U V hU hV w hw hb hd φ hφ hs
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
  have ht := h hW.isOpen hV' v _ hv hd' φ hφ hs
  simpa only [v, F, hess_shift] using ht

end TW2
