import Hessian.EstTW3Port
import Hessian.Locality
import Hessian.TW2Graph

/-! The compact inequality in the diagonal weighted limit follows from
weak continuity of the Hessian graph. The open inequality follows by the
same argument if the limiting weight is continuous. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {N : FieldOn D → Measure D}
    {a b : ℕ → FieldOn D} {f g : FieldOn D}

theorem Decreases.limit_le (hb : Decreases k b g) (i : ℕ) (x : D) : g x ≤ b i x :=
  le_of_tendsto (hb.limit x) ((eventually_ge_atTop i).mono fun _ h => hb.mono h x)

theorem Decreases.localL1 (graph : ∀ {v}, Phi k v → HasHessian k v (N v))
    (hg : Phi k g) (hb : Decreases k b g) : LocalL1 (dx D) b g := by
  intro K hK
  let d (i : ℕ) (x : D) := ENNReal.ofReal |(b i x).toReal - (g x).toReal|
  have hm (i) : Measurable (d i) := by
    simpa only [d, Real.norm_eq_abs, Pi.sub_apply] using
      ((hb.cont i).measurable.ereal_toReal.sub hg.upper.measurable.ereal_toReal).norm.ennreal_ofReal
  have hfin : (∫⁻ x in K, d 0 x ∂dx D) ≠ ∞ := by
    have hi := ((graph (hb.admissible 0)).integrable K hK).sub ((graph hg).integrable K hK)
    simpa only [d, Real.norm_eq_abs, Pi.sub_apply] using
      ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral).ne
  have hbound (i) : d i ≤ᵐ[(dx D).restrict K] d 0 := by
    filter_upwards [ae_restrict_of_ae (graph hg).finiteAE] with x hx
    have hlow (j) := EReal.toReal_le_toReal (hb.limit_le j x) hx ((hb.admissible j).noTop x)
    have hhigh := EReal.toReal_le_toReal (hb.mono (Nat.zero_le i) x)
      (hb.finite i x) ((hb.admissible 0).noTop x)
    unfold d
    rw [abs_of_nonneg (sub_nonneg.mpr (hlow i)), abs_of_nonneg (sub_nonneg.mpr (hlow 0))]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub hhigh le_rfl)
  have hl : ∀ᵐ x ∂(dx D).restrict K, Tendsto (fun i => d i x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (graph hg).finiteAE] with x hx
    have h := (EReal.tendsto_toReal (hg.noTop x) hx).comp (hb.limit x)
    simpa only [d, Function.comp_def, sub_self, abs_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((h.sub_const (g x).toReal).abs)
  simpa only [lintegral_zero] using
    (tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) (d 0) hm hbound hfin hl)

theorem Decreases.localWeak (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v))
    (hg : Phi k g) (hb : Decreases k b g) : LocalWeak (fun i => N (b i)) (N g) :=
  HasHessian.localWeak hD (fun i => graph (hb.admissible i)) (graph hg)
    (hb.localL1 graph hg)

/-- No continuity of the limiting weight is required for the compact bound. -/
theorem TW3_upper (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v))
    (hg : Phi k g) (ha : Decreases k a f) (hb : Decreases k b g) :
    UpperOnCompacts (fun i => (N (b i)).withDensity (fun x => (a i x).toENNReal))
      ((N g).withDensity (fun x => (f x).toENNReal)) := by
  let _ := (graph hg).radon.1
  exact (hb.localWeak hD graph hg).decreasing_upper
    (fun i => EReal.continuous_toENNReal.comp (ha.cont i))
    (fun i x => EReal.toENNReal_ne_top_iff.mpr ((ha.admissible i).noTop x))
    (fun _ _ hij x => EReal.toENNReal_le_toENNReal (ha.mono hij x))
    (fun x => (EReal.continuous_toENNReal.tendsto _).comp (ha.limit x))

theorem TW3_continuous (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v))
    (hf : Phi k f) (hg : Phi k g) (ha : Decreases k a f) (hb : Decreases k b g)
    (hc : Continuous f) :
    LocalWeak (fun i => (N (b i)).withDensity (fun x => (a i x).toENNReal))
      ((N g).withDensity (fun x => (f x).toENNReal)) := by
  refine ⟨TW3_upper hD graph hg ha hb, fun _ hU => ?_⟩
  exact (hb.localWeak hD graph hg).decreasing_lower (EReal.continuous_toENNReal.comp hc)
    (fun x => EReal.toENNReal_ne_top_iff.mpr (hf.noTop x))
    (fun i x => EReal.toENNReal_le_toENNReal (ha.limit_le i x)) hU

/-- The remaining direction of the weighted convergence law on open sets. -/
def TW3Lower (k : ℕ) (N : FieldOn D → Measure D) : Prop :=
  ∀ {a b : ℕ → FieldOn D} {f g : FieldOn D}, Phi k f → Phi k g →
    Decreases k a f → Decreases k b g →
    (∀ x, 0 ≤ f x) → (∀ K : Set D, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, f x ≤ (C : EReal)) →
    ∀ U : Set D, IsOpen U → (N g).withDensity (fun x => (f x).toENNReal) U ≤
      liminf (fun i => (N (b i)).withDensity (fun x => (a i x).toENNReal) U) atTop

theorem TW3_of_lower (hD : IsOpen D)
    (graph : ∀ {v}, Phi k v → HasHessian k v (N v)) (hl : TW3Lower k N) : TW3 k N :=
  fun hf hg ha hb hn hC => ⟨TW3_upper hD graph hg ha hb, hl hf hg ha hb hn hC⟩

end Hessian.Locality
