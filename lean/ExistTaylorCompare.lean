import ExistTaylorBound
import Hessian.UnitQuadratic

/-! Comparison of masses on concentric balls by a compact perturbation.
Quadratic perturbations of a Taylor polynomial have constant densities. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.Taylor
open TW2Bridge
variable {n k : ℕ} {D : Set (Point n)}

private theorem local_phi {w : D → ℝ}
    (h : ∀ x, ∃ v : D → ℝ, Continuous v ∧ Phi k (liftField v) ∧ w =ᶠ[𝓝 x] v) :
    Phi k (liftField w) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨v,hc,_,he⟩ := h x
    exact hc.continuousAt.congr he.symm
  refine ⟨(continuous_coe_real_ereal.comp hw).upperSemicontinuous,
    fun _ => EReal.coe_ne_top _,?_,?_⟩
  · rintro _ _ ⟨x,hx⟩
    exact ⟨x,hx,EReal.coe_ne_bot _⟩
  rintro x c p A hA ⟨he,ht⟩
  obtain ⟨v,_,hv,heq⟩ := h x
  refine hv.test x c p A hA ⟨?_,?_⟩
  · simpa only [liftField,heq.eq_of_nhds] using he
  filter_upwards [ht,heq] with y hy he'
  simpa only [liftField,he'] using hy

/-- The inner and outer sets need only be open. The two branches agree
after pasting the maximum because the first is strictly lower on the
boundary of the outer set. -/
theorem compare (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {u v : D → ℝ} (hu : Continuous u) (hv : Continuous v)
    (ha : Phi k (liftField u)) (hb : Phi k (liftField v))
    {S R L : Set D} (hs : IsOpen S) (hr : IsOpen R) (hl : IsCompact L)
    (hi : S ⊆ R) (hj : R ⊆ L)
    (h1 : ∀ x ∈ S, v x ≤ u x) (h2 : ∀ x ∈ L, x ∉ R → u x < v x) :
    hessianMeasure k (liftField u) S ≤ hessianMeasure k (liftField v) R := by
  classical
  let K := L ∩ {x | v x ≤ u x}
  have hK : IsCompact K := hl.inter_right (isClosed_le hv hu)
  have hKR : K ⊆ R := fun x hx => by_contra fun h => (h2 x hx.1 h).not_ge hx.2
  let w := R.piecewise (u ⊔ v) v
  have hout (x : D) (hx : x ∉ K) : w x = v x := by
    by_cases ht : x ∈ R
    · have hlt : u x < v x := lt_of_not_ge fun h => hx ⟨hj ht,h⟩
      rw [show w = R.piecewise (u ⊔ v) v by rfl,piecewise_eq_of_mem _ _ _ ht,
        Pi.sup_apply,sup_eq_right.mpr hlt.le]
    exact piecewise_eq_of_notMem _ _ _ ht
  have hw : Phi k (liftField w) := by
    apply local_phi
    intro x
    by_cases hx : x ∈ R
    · refine ⟨u ⊔ v,hu.sup hv,?_,?_⟩
      · have he : liftField (u ⊔ v) = liftField u ⊔ liftField v := by
          funext y
          exact EReal.coe_strictMono.monotone.map_max
        rw [he]
        exact ha.maximum hb
      filter_upwards [hr.mem_nhds hx] with y hy
      exact piecewise_eq_of_mem _ _ _ hy
    refine ⟨v,hv,hb,?_⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from mt (@hKR x) hx)] with y hy
    exact hout y hy
  have heq : EqOn (liftField u) (liftField w) S := by
    intro x hx
    simp only [liftField,w,piecewise_eq_of_mem _ _ _ (hi hx),Pi.sup_apply,sup_eq_left.mpr (h1 _ hx)]
  have hwS := Approx.graph_open_local hkn ho (hessian_graph hk hkn ho ha)
    (hessian_graph hk hkn ho hw) hs heq
  have hwR := patch_balance hk hkn ho hw hb hK
    (fun x hx => congrArg (fun z : ℝ => (z : EReal)) (hout x hx)) hr.measurableSet hKR
  rw [← Measure.restrict_apply_univ S, hwS,Measure.restrict_apply_univ,← hwR]
  exact measure_mono hi

theorem compare_ball (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {u v : Point n → ℝ} (hu : Continuous u) (hv : Continuous v)
    (ha : Phi k (liftField (fun x : D => u x.val)))
    (hb : Phi k (liftField (fun x : D => v x.val)))
    {a : TW2.Space n} {s r : ℝ} (hs : s ≤ r) (hD : closedBall a r ⊆ coord n ⁻¹' D)
    (h1 : ∀ z ∈ ball a s, v (coord n z) ≤ u (coord n z))
    (h2 : ∀ z ∈ sphere a r, u (coord n z) < v (coord n z)) :
    hessianMeasure k (liftField (fun x : D => u x.val)) (chart D ⁻¹' ball a s) ≤
      hessianMeasure k (liftField (fun x : D => v x.val)) (chart D ⁻¹' ball a r) := by
  have hc := (chartEmbed ho).continuous
  apply compare hk hkn ho (hu.comp continuous_subtype_val) (hv.comp continuous_subtype_val)
    ha hb (isOpen_ball.preimage hc) (isOpen_ball.preimage hc)
    (chart_compact ho (isCompact_closedBall a r) hD)
    (preimage_mono (ball_subset_ball hs)) (preimage_mono ball_subset_closedBall)
  · intro x hx
    simpa only [Function.comp_apply,chart,ContinuousLinearEquiv.apply_symm_apply] using h1 _ hx
  intro x hx hnot
  have hsph : chart D x ∈ sphere a r :=
    mem_sphere.mpr (le_antisymm hx (not_lt.mp hnot))
  simpa only [Function.comp_apply,chart,ContinuousLinearEquiv.apply_symm_apply] using h2 _ hsph

def bump (p : Point n → ℝ) (x : Point n) (b c : ℝ) :=
  p + (fun z => Quadratic.q b (-b*c) (z - x))

theorem bump_val (p : Point n → ℝ) (a z : TW2.Space n) (b c : ℝ) :
    bump p (coord n a) b c (coord n z) = p (coord n z) + b * (dist z a ^ 2 - c) := by
  simp only [bump,Pi.add_apply,Quadratic.q,← map_sub,norm_sq,dist_eq_norm]
  ring

theorem bump_smooth {p : Point n → ℝ} (hp : ContDiff ℝ 2 p)
    (x : Point n) (b c : ℝ) : ContDiff ℝ 2 (bump p x b c) :=
  hp.add ((Quadratic.smooth b (-b*c)).comp (contDiff_id.sub contDiff_const))

theorem bump_density (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {p : Point n → ℝ} (hp : ContDiff ℝ 2 p) {x : Point n}
    (he : ∀ y, hessian p y = hessian p x) {b : ℝ}
    (hb : closedCone k (hessian p x + (2*b) • 1)) (c : ℝ) :
    Phi k (liftField (fun y : D => bump p x b c y.val)) ∧
    hessianMeasure k (liftField (fun y : D => bump p x b c y.val)) =
      ENNReal.ofReal (sigma k (hessian p x + (2*b) • 1)) • dx D := by
  have hq : ContDiff ℝ 2 (fun z => Quadratic.q b (-b*c) (z - x)) :=
    (Quadratic.smooth b (-b*c)).comp (contDiff_id.sub contDiff_const)
  have hd (y : Point n) : hessian (bump p x b c) y = hessian p x + (2*b) • 1 := by
    rw [bump,Addition.hessian_sum hp.contDiffAt hq.contDiffAt,he y]
    congr 1
    have eq : fderiv ℝ (fun z => Quadratic.q b (-b*c) (z - x)) =
        fun z => fderiv ℝ (Quadratic.q b (-b*c)) (z-x) := funext fun _ => fderiv_comp_sub _
    unfold hessian
    rw [eq,fderiv_comp_sub]
    exact Quadratic.matrix _ _ _
  rw [← withDensity_const]
  exact classical_density hk hkn ho (f := fun _ => sigma k (hessian p x + (2*b) • 1))
    (bump_smooth hp x b c).contDiffOn (fun y _ => by rw [F,hd]; exact ⟨hb,rfl⟩)

theorem shift (hkn : k ≤ n) {A : Mat n} (ha : Chain.Admissible k A)
    (he : sigma k A = 1) {t : ℝ} (ht : t < 1) :
    ∃ b : ℝ, 0 < b ∧ closedCone k (A + (2*b) • 1) ∧ closedCone k (A + (2*(-b)) • 1) ∧
      t * sigma k (A + (2*b) • 1) ≤ 1 ∧ t ≤ sigma k (A + (2*(-b)) • 1) := by
  let g := fun j : ℕ => fun b : ℝ => sigma j (A + (2*b) • 1)
  have hc (j) : Continuous (g j) := by
    simp_rw [g,Sigma.sigma_eq]
    exact (MatrixPart.continuous_sigma j).comp (by fun_prop)
  have hz (j) : g j 0 = sigma j A := by simp [g]
  have hu : ∀ᶠ b in 𝓝 (0:ℝ), closedCone k (A + (2*b) • 1) := by
    have hj : ∀ᶠ b in 𝓝 (0:ℝ), ∀ j ∈ Icc 1 k, 0 < g j b := by
      refine (eventually_all_finite (finite_Icc _ _)).mpr fun j hj => ?_
      apply (hc j).continuousAt.eventually
      rw [hz]
      exact lt_mem_nhds (Reg.strict_lower_sigma hkn ha (by rw [he]; exact one_pos) hj.1 hj.2)
    exact hj.mono fun _ hb j hj hjk => (hb j ⟨hj,hjk⟩).le
  have hu' : ∀ᶠ b in 𝓝 (0:ℝ), closedCone k (A + (2*(-b)) • 1) := by
    have hn : Tendsto (fun b : ℝ => -b) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
    exact hn.eventually hu
  have he₁ : ∀ᶠ b in 𝓝 (0:ℝ), t * g k b < 1 := by
    have he' := ((hc k).tendsto 0).const_mul t
    rw [hz,he,mul_one] at he'
    exact he'.eventually_lt_const ht
  have he₂ : ∀ᶠ b in 𝓝 (0:ℝ), t < g k (-b) := by
    apply ((hc k).comp (continuous_neg)).continuousAt.eventually
    simpa only [Function.comp_apply,neg_zero,hz,he] using lt_mem_nhds ht
  obtain ⟨b,hb,hp,hm,h₁,h₂⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    (hu.and (hu'.and (he₁.and he₂)))).exists
  exact ⟨b,hb,hp,hm,h₁.le,h₂.le⟩

end Hessian.Verified.Taylor
