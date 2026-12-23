import Hessian.Dirichlet

/-! The last assertion of Corollary 1.2. Common finite boundary values
imply the collar inequality even if the functions have interior poles. -/
open Set Filter Topology
noncomputable section
namespace Hessian.Verified
variable {n : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

/-- For every positive δ the closure of the set where u exceeds v + δ
is a compact subset of Ω. No continuity of the trace is required. -/
theorem collar_of_trace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {φ : frontier Ω → ℝ}
    (hu : ∀ y : frontier Ω, Tendsto u (Filter.comap (fun x : Ω => x.val) (𝓝 y.val))
      (𝓝 (φ y : EReal)))
    (hv : ∀ y : frontier Ω, Tendsto v (Filter.comap (fun x : Ω => x.val) (𝓝 y.val))
      (𝓝 (φ y : EReal))) : CollarOrder u v := by
  intro δ hd
  let e := fun x : Ω => x.val
  let S := {x : Ω | ¬ u x ≤ v x + (δ : EReal)}
  have he : closure (e '' S) ⊆ closure Ω :=
    closure_mono (fun _ ⟨x,_,hx⟩ => hx ▸ x.property)
  have hi : closure (e '' S) ⊆ range e := by
    intro y hy
    suffices h : y ∈ Ω from ⟨⟨y,h⟩,rfl⟩
    by_contra hn
    have hy' : y ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨he hy,hn⟩
    let b : frontier Ω := ⟨y,hy'⟩
    have h : ∀ᶠ x in comap e (𝓝 y), u x ≤ v x + (δ : EReal) := by
      have hp : (φ b : EReal) < ↑(φ b + δ/2) := EReal.coe_lt_coe_iff.mpr (by linarith)
      have hm : (↑(φ b - δ/2) : EReal) < ↑(φ b) := EReal.coe_lt_coe_iff.mpr (by linarith)
      filter_upwards [(hu b).eventually_lt_const hp,(hv b).eventually_const_lt hm] with x hx h'x
      have eq : (↑(φ b + δ/2) : EReal) = ↑(φ b - δ/2) + (δ : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
      exact hx.le.trans (eq.le.trans (add_le_add_left h'x.le _))
    obtain ⟨U,hU,hsub⟩ := mem_comap.mp h
    obtain ⟨_,hz,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hy U hU
    exact hx (hsub hz)
  apply mem_cocompact.mpr
  refine ⟨e ⁻¹' closure (e '' S),?_,?_⟩
  · rw [ho.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff]
    change IsCompact (e '' (e ⁻¹' closure (e '' S)))
    rw [image_preimage_eq_of_subset hi]
    exact hb.isCompact_closure.of_isClosed_subset isClosed_closure he
  · intro x hx
    exact Classical.byContradiction fun h => hx (subset_closure (mem_image_of_mem e (show x ∈ S from h)))

end Hessian.Verified
