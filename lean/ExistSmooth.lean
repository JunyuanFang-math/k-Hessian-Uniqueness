import ExistArbitrary
import ExistBarrier
import ExistMin
import ExistPatch

/-! Smooth data on the original domain, by replacement on one
neighborhood at a time. No boundary regularity of Ω is used. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)}

/-- The intermediate lemma used in Theorem 1.3(ii). -/
theorem smooth_of_local (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hl : PatchDirichlet k Ω) : SmoothDirichlet k Ω := by
  intro f hf hc ht hp
  let _ := data_finite ho hc hf.continuous
  obtain ⟨b,hb,hbk,hbz,hb0,hbB,hbf⟩ := existence_barrier hk hkn ho f hf hc ht hp
  apply minimal_solution hk hkn ho (dataMeasure Ω f) b hb hbk hbz hb0 hbB hbf
  intro x
  obtain ⟨R,hx,hr,hcR,hsolve⟩ := hl x
  refine ⟨R,hx,hr,?_⟩
  rintro w ⟨hw,hwk,hle,hw0,hwf⟩
  obtain ⟨p,hp',hpk,hpf,htrace⟩ := hsolve f hf hp w hw
  obtain ⟨v,hv,hvk,hwv,hv0,hvf,he⟩ := local_replace hk hkn ho R hr hcR
    f hf.continuous w hw hwk hw0 hwf p hp' hpk hpf htrace
  exact ⟨v,⟨hv,hvk,hle.trans hwv,hv0,hvf⟩,hwv,he⟩

theorem existence_of_local (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (hl : PatchDirichlet k Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_smooth hk hkn ho (smooth_of_local hk hkn ho hl) μ

end Hessian.Verified
