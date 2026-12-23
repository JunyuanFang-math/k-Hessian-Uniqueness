import Hessian.TW2Operators

/-! # Lemma 2.2
Reduction to the classical one-operator subharmonic representation theorem.
In particular, the different operators need not be given the same representative.
-/
noncomputable section
open Filter Set MeasureTheory Topology
open scoped Distributions
namespace TW2
variable {n k : ℕ} {Ω : Domain n} {T : 𝓓'(Ω, ℝ)}

/-- Arbitrarily small ellipsoids at each point. Proved in Ellipsoids.lean. -/
def SmallMeans (A : Mat n) :=
  ∀ x : Space n, ∀ V ∈ 𝓝 x, ∃ t : Mean (Space n), Ellipsoid A t ∧ t.x = x ∧ t.K ⊆ V

/-- The classical linear theorem after a change of variables. -/
def LinearRepresentation (Ω : Domain n) :=
  ∀ (S : 𝓓'(Ω, ℝ)) (A : Mat n), A.PosDef →
    (PositiveFor S A ↔ ∃ u, Represents S u ∧ Admissible (Ellipsoid A) Ω u)

private lemma le_at_of_ae {A : Mat n} {v w : Space n → ℝ} (hsmall : SmallMeans A)
    (hv : Submean (Ellipsoid A) Ω v) (hw : UpperSemicontinuousOn w Ω)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → v x = w x) {x} (hx : x ∈ Ω) : v x ≤ w x := by
  by_contra! hn
  obtain ⟨c, hc, hc'⟩ := exists_between hn
  have h := hw x hx c hc
  rw [nhdsWithin_eq_nhds.mpr (Ω.isOpen.mem_nhds hx)] at h
  obtain ⟨t,ht,heq,hs⟩ := hsmall x (↑Ω ∩ {y | w y < c}) (inter_mem (Ω.isOpen.mem_nhds hx) h)
  obtain ⟨hi,hl⟩ := hv.avg t ht (hs.trans inter_subset_left)
  rw [heq] at hl
  have hb : (∫ y, v y ∂t.μ) ≤ c := by
    have hvc : v ≤ᵐ[t.μ] (fun _ => c) := by
      filter_upwards [t.carried, he.filter_mono ht.1.ae_le] with y hy hy'
      rw [hy' (hs hy).1]
      exact le_of_lt (hs hy).2
    simpa using integral_mono_ae hi (integrable_const c) hvc
  exact (hc'.not_ge (hl.trans hb))

lemma representatives_agree {A B : Mat n} {u v : Space n → EReal}
    (sa : SmallMeans A) (sb : SmallMeans B)
    (hu : Represents T u) (hv : Represents T v)
    (au : Admissible (Ellipsoid A) Ω u) (av : Admissible (Ellipsoid B) Ω v) :
    EqOn u v Ω := by
  have h := Distribution.ofFun_injective hu.2.1 hv.2.1 (hu.2.2.trans hv.2.2.symm)
  have he : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp h, hu.1, hv.1] with x he hp hq hx
    rw [← EReal.coe_toReal (au.finiteAbove x hx) (hp hx),
      ← EReal.coe_toReal (av.finiteAbove x hx) (hq hx), he hx]
  intro x hx
  have hcut (a : ℝ) : max (a : EReal) (u x) = max (a : EReal) (v x) := by
    rw [← cut_eq (au.finiteAbove x hx), ← cut_eq (av.finiteAbove x hx)]
    congr 1
    have he' : ∀ᵐ y ∂volume, y ∈ Ω → cut a u y = cut a v y :=
      he.mono fun y hy hyΩ => by simp only [cut, hy hyΩ]
    exact le_antisymm (le_at_of_ae sa (au.trunc a) (av.trunc a).usc he' hx)
      (le_at_of_ae sb (av.trunc a) (au.trunc a).usc (he'.mono fun _ h' hΩ => (h' hΩ).symm) hx)
  rcases lt_trichotomy (u x) (v x) with hlt | heq | hgt
  · obtain ⟨a,h₁,h₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    simpa [max_eq_left h₁.le, max_eq_right h₂.le, h₂.ne] using hcut a
  · exact heq
  · obtain ⟨a,h₁,h₂⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    simpa [max_eq_left h₁.le, max_eq_right h₂.le, h₂.ne'] using hcut a

/-- Positive definite tests suffice even at singular elements of the polar. -/
lemma positive_of_definite (hk : 1 ≤ k)
    (h : ∀ A : Mat n, Dual k A → A.PosDef → PositiveFor T A)
    (A : Mat n) (ha : Dual k A) : PositiveFor T A := by
  intro φ hφ
  have hlim : Tendsto (fun r : ℝ =>
      (A * distHess T φ).trace + r * ((1 : Mat n) * distHess T φ).trace)
      (𝓝[>] 0) (𝓝 ((A * distHess T φ).trace)) := by
    simpa using (tendsto_const_nhds (x := (A * distHess T φ).trace)).add
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds) |>.mul_const
        ((1 : Mat n) * distHess T φ).trace)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨hd,hp⟩ := Dual.perturb hk ha (show 0 < r from hr)
  simpa only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    using h _ hd hp φ hφ

theorem lemma2_2 (hk : 1 ≤ k) (small : ∀ A : Mat n, A.PosDef → SmallMeans A)
    (linear : LinearRepresentation Ω) :
    (∃ u, Represents T u ∧ KConvex k Ω u) ↔
    ∀ A : Mat n, Dual k A → PositiveFor T A := by
  constructor
  · rintro ⟨u, hu, hku⟩
    apply positive_of_definite hk
    intro A ha hd
    apply (linear T A hd).mpr
    exact ⟨u, hu, hku.finiteAbove, fun a => ⟨(hku.trunc a).usc, fun t ht hs =>
      (hku.trunc a).avg t ⟨A,ha,hd,ht⟩ hs⟩⟩
  · intro h
    obtain ⟨u,hu,au⟩ := (linear T 1 Matrix.PosDef.one).mp (h 1 (Dual.one hk))
    refine ⟨u,hu,au.finiteAbove,fun a => ⟨(au.trunc a).usc, ?_⟩⟩
    rintro t ⟨A,ha,hp,ht⟩ hs
    obtain ⟨v,hv,av⟩ := (linear T A hp).mp (h A ha)
    have he := representatives_agree (small 1 Matrix.PosDef.one) (small A hp) hu hv au av
    have he' (x) (hx : x ∈ t.K) : cut a u x = cut a v x := by simp only [cut, he (hs hx)]
    have hae : cut a u =ᵐ[t.μ] cut a v := t.carried.mono he'
    obtain ⟨hi,hb⟩ := (av.trunc a).avg t ht hs
    exact ⟨hi.congr hae.symm, by rw [he' _ t.xmem, integral_congr_ae hae]; exact hb⟩

end TW2
