import Hessian.Dirichlet

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω} {u v : FieldOn Ω}

/-- The barrier (j+1)ζ used in Remark 5.2 for (5.3) and (5.4). -/
def barrier (r : Ω → ℝ) (j : ℕ) : FieldOn Ω :=
  liftField (fun x => (j+1 : ℝ) * r x)

structure ExhaustionFunction (k : ℕ) (r : Ω → ℝ) : Prop where
  continuous : Continuous r
  admissible : Phi k (liftField r)
  negative : ∀ x, r x < 0
  trace : ZeroTrace (liftField r)

variable {r : Ω → ℝ}

theorem ExhaustionFunction.phi (hr : ExhaustionFunction k r) (C : Calculus k Ω M)
    (j : ℕ) : Phi k (barrier r j) := by
  by_cases hj : j = 0
  · simpa [hj, barrier] using hr.admissible
  have heq : barrier r j = perturb (liftField r) j r := by
    ext x
    simp only [barrier, liftField, perturb, ← EReal.coe_add]
    congr 1
    ring
  rw [heq]
  exact (C.addTest hr.admissible hr.admissible _
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))).1

theorem ExhaustionFunction.nonpos (hr : ExhaustionFunction k r) (j : ℕ) : barrier r j ≤ 0 :=
  fun x => EReal.coe_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hr.negative x).le)

theorem ExhaustionFunction.bounds (hr : ExhaustionFunction k r) (hu0 : u ≤ 0) (j : ℕ) :
    ZeroTrace (u ⊔ barrier r j) ∧
    ∃ C : ℝ, ∀ x, (↑(-C) : EReal) ≤ (u ⊔ barrier r j) x ∧ (u ⊔ barrier r j) x ≤ ↑C := by
  let b := fun x => (j+1 : ℝ) * r x
  have htrace : Tendsto r (cocompact Ω) (𝓝 0) :=
    EReal.tendsto_coe.mp (by rw [EReal.coe_zero]; exact hr.trace)
  have ht : Tendsto (liftField b) (cocompact Ω) (𝓝 0) := by
    rw [← EReal.coe_zero]
    exact EReal.tendsto_coe.mpr (by simpa only [mul_zero] using htrace.const_mul (j+1 : ℝ))
  have hle := sup_le hu0 (hr.nonpos j)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds le_sup_right hle, ?_⟩
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (htrace.eventually_const_lt (show (-1:ℝ) < 0 by norm_num))
  obtain ⟨d, hd⟩ := hK.bddBelow_image hr.continuous.continuousOn
  refine ⟨-((j+1:ℝ) * min d (-1)), ?_⟩
  intro x
  have hn := min_le_right d (-1 : ℝ)
  have hlow : min d (-1) ≤ r x := by
    by_cases hx : x ∈ K
    · exact (min_le_left _ _).trans (hd (mem_image_of_mem r hx))
    · exact hn.trans (le_of_lt (hsub hx))
  rw [neg_neg]
  have hneg : (j+1:ℝ) * min d (-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact ⟨le_trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ (j+1:ℝ) by positivity))) le_sup_right,
    le_trans (hle x) (EReal.coe_nonneg.mpr (neg_nonneg.mpr hneg))⟩

theorem real_sup_lift {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) (y : ℝ) :
    (x ⊔ (y : EReal)).toReal = max x.toReal y := by
  obtain ⟨z, rfl⟩ : ∃ z : ℝ, (z : EReal) = x := ⟨_, EReal.coe_toReal ht hb⟩
  rcases le_total z y with h|h
  · rw [sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, EReal.toReal_coe,
      max_eq_right h]
  · rw [sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_left h]

theorem LocalL1.liftMax {s : ℕ → FieldOn Ω} (hl : LocalL1 (dx Ω) s u)
    (C : Calculus k Ω M) (hs : ∀ i, Phi k (s i)) (hu : Phi k u) (q : Ω → ℝ) :
    LocalL1 (dx Ω) (fun i => s i ⊔ liftField q) (u ⊔ liftField q) := by
  intro K hK
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl K hK) (fun _ => zero_le)
  intro i
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (C.graph hu).finiteAE,
    ae_restrict_of_ae (C.graph (hs i)).finiteAE] with x hx hy
  simp only [Pi.sup_apply, liftField, real_sup_lift (hu.noTop x) hx, real_sup_lift ((hs i).noTop x) hy]
  exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs _ _ _)

theorem ExhaustionFunction.limit (hr : ExhaustionFunction k r) (C : Calculus k Ω M)
    (hu : Phi k u) (hu0 : u ≤ 0) :
    LocalL1 (dx Ω) (fun j => u ⊔ barrier r j) u := by
  intro K hK
  let F := fun j x => ENNReal.ofReal |((u ⊔ barrier r j) x).toReal - (u x).toReal|
  have hm : ∀ j, Measurable (F j) := fun j =>
    (((hu.maximum (hr.phi C j)).upper.measurable.ereal_toReal.sub
      hu.upper.measurable.ereal_toReal).norm).ennreal_ofReal
  have hfin := (C.graph hu).finiteAE
  have hlim : Tendsto (fun j => ∫⁻ x in K, F j x ∂dx Ω) atTop
      (𝓝 (∫⁻ _ in K, (0 : ℝ≥0∞) ∂dx Ω)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal |(u x).toReal|) hm _
      ((C.graph hu).integrable K hK).integrable.abs.lintegral_lt_top.ne
    · filter_upwards [ae_restrict_of_ae hfin] with x hx
      have ht : Tendsto (fun j : ℕ => (j+1:ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
          tendsto_natCast_atTop_atTop
      apply tendsto_const_nhds.congr'
      filter_upwards [(ht.atTop_mul_const_of_neg (hr.negative x)).eventually
        (eventually_le_atBot (u x).toReal)] with j hj
      simp only [F, barrier, Pi.sup_apply, liftField, real_sup_lift (hu.noTop x) hx, max_eq_left hj]
      simp
    · intro j
      filter_upwards [ae_restrict_of_ae hfin] with x hx
      simp only [F, barrier, Pi.sup_apply, liftField, real_sup_lift (hu.noTop x) hx]
      apply ENNReal.ofReal_le_ofReal
      have h := EReal.toReal_nonpos (hu0 x)
      have h' : (j+1:ℝ)*r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hr.negative x).le
      rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)), abs_of_nonpos h]
      linarith [max_le h h']
  simpa [F] using hlim


theorem boundary_of_barriers (C : Calculus k Ω M) (hr : ExhaustionFunction k r)
    (hu : Phi k u) (hu0 : u ≤ 0)
    (hb : MassBound (fun j => M (u ⊔ barrier r j))) : BoundaryClass k M u := by
  exact ⟨hu, fun j => u ⊔ barrier r j,
    fun j => ⟨hu.maximum (hr.phi C j), hr.bounds hu0 j⟩, hr.limit C hu hu0, hb⟩

theorem LocalWeak.massBound {ρ : ℕ → Measure Ω} {μ : Measure Ω}
    (hl : LocalWeak ρ μ) {d : ℝ≥0∞} (hb : ∀ i, ρ i univ ≤ d) :
    μ univ ≤ d := by
  have upper : limsup (fun i => ρ i univ) atTop ≤ d := by
    simpa using (limsup_le_limsup (f := atTop) (u := fun i => ρ i univ) (v := fun _ => d)
      (Eventually.of_forall hb))
  exact ((hl.2 _ isOpen_univ).trans liminf_le_limsup).trans upper

/-- Closure under local L¹ convergence with a common mass bound.
Use the fixed barrier first, then let its multiplier grow. -/
theorem boundary_closed (C : Calculus k Ω M) (B : BoundaryLaws k Ω M) (hΩ : Hyperconvex k Ω)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, BoundaryClass k M (s i)) (hu : Phi k u)
    (hu0 : u ≤ 0) (hl : LocalL1 (dx Ω) s u) (hb : MassBound (fun i => M (s i))) :
    BoundaryClass k M u := by
  obtain ⟨_, _, _, _, r, hrc, hrp, hrn, hrt⟩ := hΩ
  have hr : ExhaustionFunction k r := ⟨hrc, hrp, hrn, hrt⟩
  obtain ⟨d, hd, hm⟩ := hb
  refine boundary_of_barriers C hr hu hu0 ⟨d, hd, ?_⟩
  intro j
  let w := fun i => s i ⊔ barrier r j
  have hw (i : ℕ) : Phi k (w i) := (hs i).1.maximum (hr.phi C j)
  have hwL : LocalL1 (dx Ω) w (u ⊔ barrier r j) :=
    hl.liftMax C (fun i => (hs i).1) hu (fun x => (j+1:ℝ) * r x)
  apply (C.continuity hw (hu.maximum (hr.phi C j)) hwL).massBound
  intro i
  exact (B.upward (hs i) (hw i) le_sup_left (sup_le (B.sign (hs i)) (hr.nonpos j))).2.trans (hm i)


/-- The two compactness estimates needed for stability. These are
inputs, to be obtained from interior compactness and a uniform estimate
on the mass of |u| outside compact subsets. -/
structure Compactness (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  interior : ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k M (s i)) →
    MassBound (fun i => M (s i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Phi k v ∧ v ≤ 0 ∧ LocalL1 (dx Ω) (s ∘ φ) v
  tight : ∀ d : ℝ≥0∞, d ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set Ω, IsCompact K ∧ ∀ v, BoundaryClass k M v → M v univ ≤ d →
      (∫⁻ x in Kᶜ, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε

theorem local_to_global (A : Compactness k Ω M) {s : ℕ → FieldOn Ω}
    (hs : ∀ i, BoundaryClass k M (s i)) (hu : BoundaryClass k M u)
    (hl : LocalL1 (dx Ω) s u) {d : ℝ≥0∞} (hd : d ≠ ∞)
    (hbound : ∀ i, M (s i) univ ≤ d) (hmu : M u univ ≤ d) :
    GlobalL1 (dx Ω) s u := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, htail⟩ := A.tight d hd _ (ENNReal.half_pos hhalf.ne')
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hl K hK) _ hhalf] with i hi
  let f := fun x => ENNReal.ofReal |(s i x).toReal|
  let g := fun x => ENNReal.ofReal |(u x).toReal|
  have hf : Measurable f := (hs i).1.upper.measurable.ereal_toReal.norm.ennreal_ofReal
  rw [← lintegral_add_compl _ hK.measurableSet]
  refine le_trans (add_le_add hi ?_) (ENNReal.add_halves ε).le
  calc
    _ ≤ ∫⁻ x in Kᶜ, f x + g x ∂dx Ω := by
      apply lintegral_mono
      intro x
      dsimp only [f,g]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ ≤ ε/2/2 + ε/2/2 := by
      rw [lintegral_add_left hf]
      exact add_le_add (htail _ (hs i) (hbound i)) (htail _ hu hmu)
    _ = _ := ENNReal.add_halves _

/-- Stability follows by extracting a convergent subsequence, identifying
its limit by the measure equation and comparison, and controlling the
tail up to the boundary. -/
theorem stability (C : Calculus k Ω M) (P : PoleConstruction k Ω M) (B : BoundaryLaws k Ω M)
    (A : Compactness k Ω M) (hΩ : Hyperconvex k Ω)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, BoundaryClass k M (s i)) (hu : BoundaryClass k M u)
    (hb : MassBound (fun i => M (s i))) (hl : LocalWeak (fun i => M (s i)) (M u)) :
    GlobalL1 (dx Ω) s u := by
  let _ := hΩ.1.locallyCompactSpace
  obtain ⟨d, hd, hm⟩ := hb
  apply local_to_global A hs hu _ hd hm (hl.massBound hm)
  intro K hK
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨θ, _, hθ⟩ := strictMono_subseq_of_tendsto_atTop hψ
  obtain ⟨φ, hφ, v, hv, hv0, hvL⟩ := A.interior (s ∘ (ψ ∘ θ)) (fun i => hs _)
    ⟨d, hd, fun i => hm _⟩
  have hvb := boundary_closed C B hΩ (s := (s ∘ (ψ ∘ θ)) ∘ φ)
    (fun i => hs _) hv hv0 hvL ⟨d, hd, fun i => hm _⟩
  have he := (C.continuity (fun i => (hs _).1) hv hvL).unique
    (hl.subsequence (hθ.comp hφ)) (C.graph hv).radon (C.graph hu.1).radon
  have eq := unique_boundary C P B hvb hu he
  subst v
  exact ⟨θ ∘ φ, hvL K hK⟩


/-- Inputs for the exhaustion proof of existence. A i is the Hessian
operator on O i with its values extended by zero as measures on Ω.
Only the restriction of each admissible field to O i is relevant to A i.
The classical Dirichlet theorem and local compactness must supply the
functions f and a subsequential limit. The limit is not assumed to have
any trace or to satisfy the target measure equation. -/
structure ExhaustionData (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω)
    (μ : Measure Ω) where
  O : ℕ → Set Ω
  relativelyCompact : ∀ i, IsCompact (closure (O i))
  openSets : ∀ i, IsOpen (O i)
  nonempty : ∀ i, (O i).Nonempty
  increasing : Monotone O
  cover : ⋃ i, O i = univ
  adm : ℕ → FieldOn Ω → Prop
  A : ℕ → FieldOn Ω → Measure Ω
  clip : ∀ i v w, adm i v → Phi k w → adm i (v ⊔ w)
  balance : ∀ i v w, adm i v → adm i w →
    ∀ K, IsCompact K → K ⊆ O i → (∀ x ∈ O i, x ∉ K → v x = w x) →
      A i v univ = A i w univ
  continuity : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ s : ℕ → FieldOn Ω, (∀ i, adm (φ i) (s i)) →
    ∀ u, Phi k u → LocalL1 (dx Ω) s u → LocalWeak (fun i => A (φ i) (s i)) (M u)
  f : ℕ → Ω → ℝ
  solves : ∀ i, adm i (liftField (f i))
  boundary : ∀ i, ∀ δ : ℝ, δ < 0 → ∃ K, IsCompact K ∧ K ⊆ O i ∧
    ∀ x ∈ O i, x ∉ K → δ ≤ f i x
  bounded : MassBound (fun i => A i (liftField (f i)))
  data : LocalWeak (fun i => A i (liftField (f i))) μ
  compact : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, Phi k u ∧ u ≤ 0 ∧
    LocalL1 (dx Ω) (fun i => liftField (f (φ i))) u

variable {μ : Measure Ω}

theorem ExhaustionData.clip_mass (D : ExhaustionData k Ω M μ)
    (C : Calculus k Ω M) (hr : ExhaustionFunction k r) (i j : ℕ) :
    D.A i (liftField (D.f i) ⊔ barrier r j) univ = D.A i (liftField (D.f i)) univ := by
  obtain ⟨y, _, hmax⟩ := (D.relativelyCompact i).exists_isMaxOn
    (D.nonempty i).closure hr.continuous.continuousOn
  obtain ⟨K, hK, hsub, hcollar⟩ := D.boundary i (r y) (hr.negative y)
  apply D.balance i _ _ (D.clip i _ _ (D.solves i) (hr.phi C j)) (D.solves i) K hK hsub
  intro x hx hnx
  rw [Pi.sup_apply]
  apply sup_eq_left.mpr
  apply EReal.coe_le_coe
  calc
    (j+1 : ℝ) * r x ≤ r x := by nlinarith [hr.negative x, Nat.cast_nonneg (α := ℝ) j]
    _ ≤ r y := hmax (subset_closure hx)
    _ ≤ D.f i x := hcollar x hx hnx

/-- The existence part of Theorem 1.4, conditional on the classical
domain-exhaustion data and the stated calculus. -/
theorem existence (C : Calculus k Ω M) (hΩ : Hyperconvex k Ω) (hμ : Radon μ)
    (D : ExhaustionData k Ω M μ) : ∃ u, BoundaryClass k M u ∧ M u = μ := by
  let _ := hΩ.1.locallyCompactSpace
  obtain ⟨φ, hφ, w, hw, hw0, hl⟩ := D.compact
  have hconv := D.continuity φ hφ _ (fun _ => D.solves _) w hw hl
  refine ⟨w, ?_, hconv.unique (D.data.subsequence hφ) (C.graph hw).radon hμ⟩
  obtain ⟨_, _, _, _, r, hrc, hrp, hrn, hrt⟩ := hΩ
  have hr : ExhaustionFunction k r := ⟨hrc, hrp, hrn, hrt⟩
  obtain ⟨d, hd, hm⟩ := D.bounded
  refine boundary_of_barriers C hr hw hw0 ⟨d, hd, ?_⟩
  intro j
  let s := fun i => liftField (D.f (φ i)) ⊔ barrier r j
  have hs : LocalL1 (dx Ω) s (w ⊔ barrier r j) := by
    intro K hK
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hl K hK) (fun _ => zero_le)
    intro i
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (C.graph hw).finiteAE] with x hx
    simp only [s, Pi.sup_apply, barrier, liftField, real_sup_lift (hw.noTop x) hx,
      real_sup_lift (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
    exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs _ _ _)
  apply (D.continuity φ hφ s (fun i => D.clip _ _ _ (D.solves _) (hr.phi C j))
    _ (hw.maximum (hr.phi C j)) hs).massBound
  intro i
  exact (D.clip_mass C hr (φ i) j).le.trans (hm (φ i))

theorem existence_unique (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (hΩ : Hyperconvex k Ω) (hμ : Radon μ)
    (D : ExhaustionData k Ω M μ) : ∃! u, BoundaryClass k M u ∧ M u = μ := by
  obtain ⟨w, hw, he⟩ := existence C hΩ hμ D
  exact ⟨w, ⟨hw, he⟩, fun v hv => unique_boundary C P B hv.1 hw (hv.2.trans he.symm)⟩


/-- The compactness of the majorants in the enclosing-ball argument.
For the application, take the majorants to be minus the solutions on
the ball restricted to Ω. -/
def HasMajorants (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop :=
  ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k M (s i)) →
    MassBound (fun i => M (s i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℕ → Ω → ℝ) (f : Ω → ℝ),
      Measurable f ∧ Integrable f (dx Ω) ∧
      (∀ i, ∀ᵐ x ∂dx Ω, |(s (φ i) x).toReal| ≤ g i x) ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |g i x - f x| ∂dx Ω) atTop (𝓝 0)

theorem tail_vanish (K : CompactExhaustion Ω) {f : Ω → ℝ}
    (hm : Measurable f) (hf : Integrable f (dx Ω)) :
    Tendsto (fun i => ∫⁻ x in (K i)ᶜ, ENNReal.ofReal |f x| ∂dx Ω) atTop (𝓝 0) := by
  let g := fun x => ENNReal.ofReal |f x|
  have hg : Measurable g := hm.norm.ennreal_ofReal
  let F := fun i => (K i)ᶜ.indicator g
  have hl : Tendsto (fun i => ∫⁻ x, F i x ∂dx Ω) atTop (𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂dx Ω)) := by
    refine tendsto_lintegral_of_dominated_convergence g
      (fun i => hg.indicator (K.isCompact i).measurableSet.compl) ?_
      hf.abs.lintegral_lt_top.ne ?_
    · intro i
      exact Eventually.of_forall (fun x => indicator_le_self' (fun _ _ => zero_le) _)
    · apply Eventually.of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ j, K j by rw [K.iUnion_eq]; trivial)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop i] with j hj
      exact (indicator_of_notMem (show x ∉ (K j)ᶜ from fun h => h (K.subset hj hi)) g).symm
  simp only [lintegral_zero] at hl
  apply hl.congr'
  exact Eventually.of_forall fun i => lintegral_indicator (K.isCompact i).measurableSet.compl g

theorem tight_of_majorants (hΩ : IsOpen Ω) (h : HasMajorants k Ω M)
    (d : ℝ≥0∞) (hd : d ≠ ∞) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set Ω, IsCompact K ∧ ∀ v, BoundaryClass k M v → M v univ ≤ d →
      (∫⁻ x in Kᶜ, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε := by
  let _ := hΩ.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  by_contra hn
  push Not at hn
  choose s hs hm hbad using (fun i => hn (K i) (K.isCompact i))
  obtain ⟨φ, hφ, g, f, hfm, hfi, hdom, hlim⟩ := h s hs ⟨d, hd, hm⟩
  have a := ENNReal.tendsto_nhds_zero.mp ((tail_vanish K hfm hfi).comp hφ.tendsto_atTop)
    _ (ENNReal.half_pos hε.ne')
  have b := ENNReal.tendsto_nhds_zero.mp hlim _ (ENNReal.half_pos hε.ne')
  obtain ⟨i, hi, hj⟩ := (a.and b).exists
  apply (hbad (φ i)).not_ge
  let G := fun x => ENNReal.ofReal |f x|
  let H := fun x => ENNReal.ofReal |g i x - f x|
  calc
    _ ≤ ∫⁻ x in (K (φ i))ᶜ, G x + H x ∂dx Ω := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (hdom i)] with x hx
      dsimp only [G, H]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      linarith [le_abs_self (g i x - f x), le_abs_self (f x)]
    _ ≤ ε/2 + ε/2 := by
      have hG : Measurable G := hfm.norm.ennreal_ofReal
      rw [lintegral_add_left hG]
      exact add_le_add hi (le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) hj)
    _ = _ := ENNReal.add_halves ε


/-- Stability assuming local compactness and the compactness of the
majorants. No tightness or convergence at the boundary is assumed. -/
theorem stability_of_majorants (C : Calculus k Ω M) (P : PoleConstruction k Ω M)
    (B : BoundaryLaws k Ω M) (hΩ : Hyperconvex k Ω)
    (hc : ∀ s : ℕ → FieldOn Ω, (∀ i, BoundaryClass k M (s i)) →
      MassBound (fun i => M (s i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Phi k v ∧ v ≤ 0 ∧ LocalL1 (dx Ω) (s ∘ φ) v)
    (hm : HasMajorants k Ω M)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, BoundaryClass k M (s i)) (hu : BoundaryClass k M u)
    (hb : MassBound (fun i => M (s i))) (hl : LocalWeak (fun i => M (s i)) (M u)) :
    GlobalL1 (dx Ω) s u :=
  stability C P B ⟨hc, tight_of_majorants hΩ.1 hm⟩ hΩ hs hu hb hl

end Hessian
