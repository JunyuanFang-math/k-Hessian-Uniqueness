import ExistTaylorCompare

/-! Density at a point of quadratic approximation. We compare on balls of
radii tr and r, then repeat the comparison at scale r/t to obtain both
estimates on a single ball. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified.Taylor
open TW2Bridge
variable {n k : ℕ} {D : Set (Point n)}

theorem chart_volume (ho : IsOpen D) {S : Set (TW2.Space n)}
    (hs : S ⊆ coord n ⁻¹' D) : dx D (chart D ⁻¹' S) = volume S := by
  have hp : MeasurePreserving (chart D) (dx D) (volume.restrict (coord n ⁻¹' D)) := by
    have h := (coord_symm_volume n).restrict_preimage
      (ho.measurableSet.preimage (coord n).continuous.measurable)
    rw [show (coord n).symm ⁻¹' (coord n ⁻¹' D) = D by ext; simp] at h
    exact h.comp (measurePreserving_subtype_coe ho.measurableSet)
  rw [← (chartEmbed ho).measurableEmbedding.map_apply, hp.map_eq, Measure.restrict_eq_self _ hs]

private theorem vol_ratio (hn : 1 ≤ n) (ho : IsOpen D)
    {a : TW2.Space n} {t r : ℝ} (ht : 0 < t) (hi : t*r ≤ r)
    (hD : closedBall a r ⊆ coord n ⁻¹' D) :
    dx D (chart D ⁻¹' ball a (t*r)) = ENNReal.ofReal (t^n) * dx D (chart D ⁻¹' ball a r) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hb := ball_subset_closedBall.trans hD
  have he : Module.finrank ℝ (TW2.Space n) = n := by
    exact (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)).trans (Fintype.card_fin n)
  rw [chart_volume ho ((ball_subset_ball hi).trans hb),chart_volume ho hb,
      Measure.addHaar_ball_mul volume a ht.le r, Measure.addHaar_ball_center volume a r, he]

private theorem two_radii (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {u : Point n → ℝ} (hu : Continuous u)
    (ha : Phi k (liftField (fun x : D => u x.val))) {a : TW2.Space n}
    (hx : coord n a ∈ D) (hp : PeanoOne k u (coord n a)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let μ := hessianMeasure k (liftField (fun x : D => u x.val))
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal t * μ (chart D ⁻¹' ball a (t*r)) ≤ dx D (chart D ⁻¹' ball a r) ∧
      ENNReal.ofReal t * dx D (chart D ⁻¹' ball a (t*r)) ≤ μ (chart D ⁻¹' ball a r) ∧
      dx D (chart D ⁻¹' ball a (t*r)) = ENNReal.ofReal (t^n) * dx D (chart D ⁻¹' ball a r) := by
  intro μ
  obtain ⟨p,hp,he,hf,hpe⟩ := hp
  have had : Chain.Admissible k (hessian p (coord n a)) := by
    refine ⟨?_,(hf _).1⟩
    ext i j
    exact hp.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  obtain ⟨b,hb,hplus,hminus,hupper,hlower⟩ := shift hkn had (hf _).2 ht'
  let ε := b * (1 - t^2) / 4
  have hε : 0 < ε := by
    have : 0 < 1 - t^2 := by nlinarith
    exact div_pos (mul_pos hb this) (by norm_num)
  have hpnt : ∀ᶠ z in 𝓝 a, coord n z ∈ D ∧
      |u (coord n z) - p (coord n z)| ≤ ε * ‖coord n z - coord n a‖^2 :=
    ((coord n).continuous.tendsto a).eventually
      ((eventually_mem_set.mpr (ho.mem_nhds hx)).and (hpe ε hε))
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.eventually_iff.mp hpnt
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds]
    with r hr hR'
  change 0 < r at hr
  have hi : t*r ≤ r := mul_le_of_le_one_left hr.le ht'.le
  have hD : closedBall a r ⊆ coord n ⁻¹' D :=
    fun z hz => (hs (closedBall_subset_closedBall hR'.le hz)).1
  have herr (z : TW2.Space n) (hz : z ∈ closedBall a r) :
      |u (coord n z) - p (coord n z)| ≤ ε * r^2 := by
    have h := (hs (closedBall_subset_closedBall hR'.le hz)).2
    rw [← map_sub] at h
    have hd : ‖z-a‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((coord_norm _).trans hd) 2) hε.le)
  let c := ((t*r)^2 + r^2) / 2
  have inner (z : TW2.Space n) (hz : z ∈ ball a (t*r)) :
      bump p (coord n a) b c (coord n z) ≤ u (coord n z) ∧
      u (coord n z) ≤ bump p (coord n a) (-b) c (coord n z) := by
    rw [bump_val,bump_val]
    have he' := abs_le.mp (herr z (ball_subset_closedBall (ball_subset_ball hi hz)))
    have hd : b * (dist z a ^ 2 - c) ≤ -(ε * r^2) := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hz).le 2) hb.le
      have hpos := mul_pos hε (sq_pos_of_pos hr)
      unfold ε at *
      unfold c
      linarith only [h,hpos]
    constructor <;> linarith only [hd,he'.1,he'.2]
  have outer (z : TW2.Space n) (hz : z ∈ sphere a r) :
      u (coord n z) < bump p (coord n a) b c (coord n z) ∧
      bump p (coord n a) (-b) c (coord n z) < u (coord n z) := by
    rw [bump_val,bump_val,mem_sphere.mp hz]
    have he' := abs_le.mp (herr z (sphere_subset_closedBall hz))
    have hd : b * (r ^ 2 - c) = 2 * (ε * r^2) := by unfold c ε; ring
    have hpos := mul_pos hε (sq_pos_of_pos hr)
    constructor <;> linarith only [hd,hpos,he'.1,he'.2]
  obtain ⟨hq,hμ⟩ := bump_density hk hkn ho hp he hplus c
  obtain ⟨hq',hμ'⟩ := bump_density hk hkn ho hp he hminus c
  refine ⟨?_,?_,vol_ratio (hk.trans hkn) ho ht hi hD⟩
  · have h := compare_ball hk hkn ho hu (bump_smooth hp _ _ _).continuous ha hq hi hD
      (fun z hz => (inner z hz).1) (fun z hz => (outer z hz).1)
    rw [hμ,smul_apply,smul_eq_mul] at h
    apply (mul_le_mul_right h _).trans
    rw [← mul_assoc,← ENNReal.ofReal_mul ht.le]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hupper) _).trans_eq
      (by rw [ENNReal.ofReal_one,one_mul])
  have h := compare_ball hk hkn ho (bump_smooth hp _ _ _).continuous hu hq' ha hi hD
    (fun z hz => (inner z hz).2) (fun z hz => (outer z hz).2)
  rw [hμ',smul_apply,smul_eq_mul] at h
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hlower) _).trans h

theorem density (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen D)
    {u : Point n → ℝ} (hu : Continuous u)
    (ha : Phi k (liftField (fun x : D => u x.val))) {a : TW2.Space n}
    (hx : coord n a ∈ D) (hp : PeanoOne k u (coord n a)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let μ := hessianMeasure k (liftField (fun x : D => u x.val))
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (t^(n+1)) * μ (chart D ⁻¹' ball a r) ≤ dx D (chart D ⁻¹' ball a r) ∧
      ENNReal.ofReal (t^(n+1)) * dx D (chart D ⁻¹' ball a r) ≤ μ (chart D ⁻¹' ball a r) := by
  intro μ
  have h := two_radii hk hkn ho hu ha hx hp ht ht'
  have htend : Tendsto (fun r : ℝ => r / t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const t
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr ht
  filter_upwards [h,htend.eventually h] with r hr hr'
  rw [mul_div_cancel₀ _ ht.ne'] at hr'
  rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg ht.le _)]
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_right hr'.1 _).trans_eq hr'.2.2.symm
  rw [mul_comm (ENNReal.ofReal (t^n)) _,mul_assoc,← hr.2.2]
  exact hr.2.1

end Hessian.Verified.Taylor
