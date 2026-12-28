import Hessian.ApproxTest
import Hessian.MixedCone
import Hessian.Quadratic

/-! Classical comparison and uniqueness in [35, Theorem 3.2].

For these conclusions boundedness and openness of the domain suffice.
No solvability or regularity theorem for the Dirichlet problem is used. -/
open Filter Topology Set
noncomputable section
namespace Hessian.TW10

variable {n k : ℕ} {Ω : Set (Point n)} {u v : Point n → ℝ}

private theorem hessian_sub {x : Point n} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) : hessian (u-v) x = hessian u x - hessian v x := by
  have hd : fderiv ℝ (u-v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  unfold hessian
  rw [hd.fderiv_eq, fderiv_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

/-- At a local minimum, subtracting the attained value produces a smooth
upper test for the zero function. -/
private theorem at_min {g : Point n → ℝ} {x : Point n}
    (hg : ContDiffAt ℝ 2 g x) (hm : IsLocalMin g x) :
    Chain.Admissible k (hessian g x) := by
  have he : hessian (fun y => g y - g x) x = hessian g x := by
    have hf : fderiv ℝ (fun y => g y - g x) = fderiv ℝ g :=
      funext fun _ => fderiv_sub_const _
    unfold hessian
    rw [hf]
  refine ⟨?_,?_⟩
  · ext i j
    exact hg.isSymmSndFDerivAt (by simp) _ _
  rw [← he]
  apply Approx.test_smooth (Locality.zero_admissible isOpen_univ)
    (x := (⟨x,mem_univ x⟩ : (univ : Set (Point n)))) (hg.sub contDiffAt_const)
  · simp
  · have h : ∀ᶠ y in 𝓝 x, g x ≤ g y := hm
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hy)

/-- The equation is strictly ordered at a minimum after a positive
quadratic perturbation. Only u needs to be admissible. -/
private theorem strict_at_min (hk : 1 ≤ k) (hkn : k ≤ n) {x : Point n}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (ha : closedCone k (hessian u x)) {ε : ℝ} (hε : 0 < ε)
    (hm : IsLocalMin (v-u-Quadratic.q ε 0) x) : F k u x < F k v x := by
  have hq : ContDiffAt ℝ 2 (Quadratic.q ε 0) x := (Quadratic.smooth _ _).contDiffAt
  have hg : Chain.Admissible k (hessian (v-u-Quadratic.q ε 0) x) :=
    at_min ((hv.sub hu).sub hq) hm
  rw [hessian_sub (u := v-u) (hv.sub hu) hq,hessian_sub hv hu] at hg
  have hu' : Chain.Admissible k (hessian u x) := by
    refine ⟨?_,ha⟩
    ext i j
    exact hu.isSymmSndFDerivAt (by simp) _ _
  have hq' : Chain.Admissible k (hessian (Quadratic.q ε 0) x) := by
    refine ⟨?_,Quadratic.cone hε.le _ _⟩
    ext i j
    exact hq.isSymmSndFDerivAt (by simp) _ _
  have hp : 0 < sigma k (hessian (Quadratic.q ε 0) x) := by
    rw [Quadratic.matrix,Chain.sigma_smul,Quadratic.sigma_one]
    exact mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  have hmix := ConeAddition.mixed hkn
  have hd := hg.add hq' hmix
  have hs := hmix _ _ hg hq' k hk le_rfl
  rw [sub_add_cancel] at hd hs
  have hpos := (add_pos_of_nonneg_of_pos (hg.2 k hk le_rfl) hp).trans_le hs
  have hsum := hmix _ _ hu' hd k hk le_rfl
  rw [add_sub_cancel] at hsum
  exact (lt_add_of_pos_right _ hpos).trans_le hsum

/-- Classical comparison on a bounded open set. No boundary differentiability
is needed, and only the function with the larger Hessian operator is required
to be k-admissible. -/
theorem comparison (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hu₂ : ContDiffOn ℝ 2 u Ω) (hv₂ : ContDiffOn ℝ 2 v Ω)
    (ha : ∀ x ∈ Ω, closedCone k (hessian u x))
    (hF : ∀ x ∈ Ω, F k v x ≤ F k u x) (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro y hy
  by_contra! h
  obtain ⟨B,hB⟩ := hb.isCompact_closure.bddAbove_image
    (Quadratic.smooth_sq (n := n)).continuous.continuousOn
  obtain ⟨ε,hε,hs⟩ := exists_pos_mul_lt (sub_pos.mpr h) B
  let g := v - u - Quadratic.q ε 0
  have hc : ContinuousOn g (closure Ω) :=
    (hv.sub hu).sub (Quadratic.smooth _ _).continuous.continuousOn
  obtain ⟨x,hx,hm⟩ := hb.isCompact_closure.exists_isMinOn ⟨y,hy⟩ hc
  have hi : x ∈ Ω := by
    by_contra hx'
    have hfr : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hx,hx'⟩
    have hm' : g x ≤ g y := hm hy
    have hsq : 0 ≤ Quadratic.normSq y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hbx : Quadratic.normSq x ≤ B := hB ⟨x,hx,rfl⟩
    simp only [g,Pi.sub_apply,Quadratic.q,add_zero] at hm'
    linarith [hbd x hfr, mul_le_mul_of_nonneg_left hbx hε.le, mul_nonneg hε.le hsq]
  have hn := ho.mem_nhds hi
  exact (strict_at_min hk hkn (hu₂.contDiffAt hn) (hv₂.contDiffAt hn)
    (ha x hi) hε (hm.isLocalMin (mem_of_superset hn subset_closure))).not_ge (hF x hi)

/-- Nonconstant data are allowed. The inequalities are imposed directly on
the right-hand sides and on the traces. -/
theorem ordered_data (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hu₂ : ContDiffOn ℝ 2 u Ω) (hv₂ : ContDiffOn ℝ 2 v Ω)
    (ha : ∀ x ∈ Ω, closedCone k (hessian u x))
    {f g φ ψ : Point n → ℝ}
    (hfu : EqOn (F k u) f Ω) (hgv : EqOn (F k v) g Ω)
    (hφ : EqOn u φ (frontier Ω)) (hψ : EqOn v ψ (frontier Ω))
    (hfg : ∀ x ∈ Ω, g x ≤ f x) (hφψ : ∀ x ∈ frontier Ω, φ x ≤ ψ x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  comparison hk hkn ho hb hu hv hu₂ hv₂ ha
    (fun x hx => (hgv hx).trans_le ((hfg x hx).trans_eq (hfu hx).symm))
    (fun x hx => (hφ hx).trans_le ((hφψ x hx).trans_eq (hψ hx).symm))

/-- The uniqueness assertion in [35, Theorem 3.2], under weaker domain and
regularity assumptions. The data need not be strictly positive. -/
theorem uniqueness (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hu₂ : ContDiffOn ℝ 2 u Ω) (hv₂ : ContDiffOn ℝ 2 v Ω)
    (ha : ∀ x ∈ Ω, closedCone k (hessian u x))
    (hb' : ∀ x ∈ Ω, closedCone k (hessian v x))
    {f φ : Point n → ℝ} (hfu : EqOn (F k u) f Ω) (hfv : EqOn (F k v) f Ω)
    (hφu : EqOn u φ (frontier Ω)) (hφv : EqOn v φ (frontier Ω)) :
    EqOn u v (closure Ω) := by
  intro x hx
  exact le_antisymm
    (ordered_data hk hkn ho hb hu hv hu₂ hv₂ ha hfu hfv hφu hφv
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) x hx)
    (ordered_data hk hkn ho hb hv hu hv₂ hu₂ hb' hfv hfu hφv hφu
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) x hx)

end Hessian.TW10
