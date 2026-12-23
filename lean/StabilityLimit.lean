import SectionFive

/-! Local L¹ completeness on an open set. On each compact set the
sequence need only be integrable eventually. This formulation also
allows approximants on an increasing sequence of subdomains. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
namespace InteriorLimit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ → X → ℝ}

private theorem complete
    (hi : ∀ᶠ i in atTop, Integrable (p i) μ)
    (hc : Tendsto (fun z : ℕ × ℕ => ∫ x, |p z.1 x - p z.2 x| ∂μ) atTop (𝓝 0)) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧
      Tendsto (fun i => ∫ x, |p i x - f x| ∂μ) atTop (𝓝 0) := by
  classical
  let a := fun i => if h : Integrable (p i) μ then h.toL1 (p i) else 0
  have hrep : ∀ᶠ i in atTop, ⇑(a i) =ᵐ[μ] p i := by
    filter_upwards [hi] with i h
    simpa [a,h] using h.coeFn_toL1
  have ha : CauchySeq a := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply hc.congr'
    filter_upwards [Reg.Window.fst_top.eventually hrep,Reg.Window.snd_top.eventually hrep]
      with z h₁ h₂
    erw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [h₁,h₂] with x hx hy
    simp only [Real.dist_eq,hx,hy]
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete ha
  refine ⟨f,(Lp.stronglyMeasurable f).measurable,L1.integrable_coeFn f,?_⟩
  apply (tendsto_iff_dist_tendsto_zero.mp hf).congr'
  filter_upwards [hrep] with i hi'
  erw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hi'] with x hx
  simp only [Real.dist_eq,hx]

private theorem agree {a b : X → ℝ}
    (hi : ∀ᶠ i in atTop, Integrable (p i) μ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hta : Tendsto (fun i => ∫ x, |p i x - a x| ∂μ) atTop (𝓝 0))
    (htb : Tendsto (fun i => ∫ x, |p i x - b x| ∂μ) atTop (𝓝 0)) : a =ᵐ[μ] b := by
  have h := hta.add htb
  rw [add_zero] at h
  have z : (∫ x, |a x - b x| ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto h ?_) (integral_nonneg fun _ => abs_nonneg _)
    filter_upwards [hi] with i hi'
    simpa only [abs_sub_comm (a _) (p i _)] using Reg.abs_triangle ha hi' hb
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (ha.sub hb).abs).mp z
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

private theorem smaller {a : X → ℝ} {K L : Set X} (hs : K ⊆ L)
    (hi : ∀ᶠ i in atTop, IntegrableOn (p i) L μ) (ha : IntegrableOn a L μ)
    (ht : Tendsto (fun i => ∫ x in L, |p i x - a x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in K, |p i x - a x| ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hi] with i hi'
  exact setIntegral_mono_set (hi'.sub ha).integrable.abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hs h)

variable {n : ℕ} {Ω : Set (Point n)}

theorem compact_preimage {K : Set (Point n)} (hK : IsCompact K) (hs : K ⊆ Ω) :
    IsCompact ((Subtype.val : Ω → Point n) ⁻¹' K) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]

/-- The local limits agree almost everywhere on overlaps. Choose their
representatives on successive layers of a compact exhaustion. -/
theorem local_limit (ho : IsOpen Ω) {u : ℕ → Point n → ℝ}
    (hi : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, IntegrableOn (u i) K volume)
    (hc : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → Tendsto (fun z : ℕ × ℕ =>
      ∫ x in K, |u z.1 x - u z.2 x|) atTop (𝓝 0)) :
    ∃ f : Point n → ℝ, Measurable f ∧
      (∀ K : Set (Point n), IsCompact K → K ⊆ Ω → IntegrableOn f K volume) ∧
      ∀ K : Set (Point n), IsCompact K → K ⊆ Ω →
        Tendsto (fun i => ∫ x in K, |u i x - f x|) atTop (𝓝 0) := by
  classical
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  let B (l : ℕ) := Subtype.val '' E l
  have hB (l) : IsCompact (B l) := (E.isCompact l).image continuous_subtype_val
  have sub (l) : B l ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hs {l j : ℕ} (h : l ≤ j) : B l ⊆ B j := image_mono (E.subset h)
  have cover (K) (hK : IsCompact K) (h : K ⊆ Ω) : ∃ l, K ⊆ B l := by
    obtain ⟨l,hl⟩ := E.exists_superset_of_isCompact (compact_preimage hK h)
    exact ⟨l,(image_preimage_eq_of_subset (f := (Subtype.val : Ω → Point n))
      (by rwa [Subtype.range_val] : K ⊆ _)).ge.trans (image_mono hl)⟩
  have hi' (l) := hi _ (hB l) (sub l)
  choose g hg hgi ht using fun l => complete (hi' l) (hc _ (hB l) (sub l))
  have heq (l j : ℕ) (hle : l ≤ j) : g l =ᵐ[volume.restrict (B l)] g j :=
    agree (hi' l) (hgi l) (IntegrableOn.mono_set (hgi j) (hs hle)) (ht l)
      (smaller (hs hle) (hi' j) (hgi j) (ht j))
  have hex (x : Point n) : ∃ l, x ∈ B l ∪ Ωᶜ := by
    by_cases h : x ∈ Ω
    · obtain ⟨l,hl⟩ := E.exists_mem ⟨x,h⟩
      exact ⟨l,Or.inl ⟨⟨x,h⟩,hl,rfl⟩⟩
    · exact ⟨0,Or.inr h⟩
  let f := fun x => g (Nat.find (hex x)) x
  have hm : Measurable f := Measurable.find (p := fun l x => x ∈ B l ∪ Ωᶜ)
    hg (fun l => (hB l).measurableSet.union ho.measurableSet.compl) hex
  have hf (l) : f =ᵐ[volume.restrict (B l)] g l := by
    have all : ∀ᵐ x ∂volume, ∀ j : ℕ, j ≤ l → x ∈ B j → g j x = g l x := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j ≤ l
      · exact ((ae_restrict_iff' (hB j).measurableSet).mp (heq j l hj)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hj h).elim
    filter_upwards [ae_restrict_of_ae all,ae_restrict_mem (hB l).measurableSet] with x hx hxl
    exact hx (Nat.find (hex x)) (Nat.find_min' _ (Or.inl hxl : x ∈ B l ∪ Ωᶜ))
      ((Nat.find_spec (hex x)).resolve_right (fun h => h (sub l hxl)))
  have fi (l) : IntegrableOn f (B l) volume := (hgi l).congr (hf l).symm
  refine ⟨f,hm,?_,?_⟩
  · intro K hK hsK
    obtain ⟨l,hl⟩ := cover K hK hsK
    exact (fi l).mono_set hl
  · intro K hK hsK
    obtain ⟨l,hl⟩ := cover K hK hsK
    apply smaller hl (hi' l) (fi l)
    refine (ht l).congr fun i => ?_
    exact integral_congr_ae ((hf l).symm.mono fun x hx =>
      congrArg (fun t => |u i x - t|) hx)

end InteriorLimit
end Hessian.Verified
