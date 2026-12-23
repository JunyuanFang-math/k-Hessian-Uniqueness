import Hessian.EstAdditionPhi

/-! Admissibility of the composition in (3.1). Each finite contact from
above also touches a positive linear combination of the two fields.
The coefficients are determined by the ratio at the contact point. -/
open Set Filter Topology
noncomputable section
namespace Hessian.Reg

variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

/-- Use the union of the pole sets for the singular values of G. -/
def composite (u v : FieldOn Ω) (x : Ω) : EReal :=
  if u x = ⊥ ∨ v x = ⊥ then ⊥ else (Chain.G (u x).toReal (v x).toReal : EReal)

theorem composite_bot (u v : FieldOn Ω) (x : Ω) :
    composite u v x = ⊥ ↔ u x = ⊥ ∨ v x = ⊥ := by
  unfold composite
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (EReal.coe_ne_bot _) ‹_›

private def plane (t a b : ℝ) := (1 + (1 - t)^2) * a + (1 + t^2) * b

private theorem plane_error {a b : ℝ} (ha : a < 0) (hb : b < 0) (t : ℝ) :
    plane t a b - Chain.G a b = ((a+b)*t-a)^2 / (a+b) := by
  have h := (add_neg ha hb).ne
  unfold plane Chain.G
  field_simp
  ring

private theorem plane_le {a b : ℝ} (ha : a < 0) (hb : b < 0) (t : ℝ) :
    plane t a b ≤ Chain.G a b := by
  rw [← sub_nonpos, plane_error ha hb]
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (add_neg ha hb).le

private theorem plane_eq {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    plane (a/(a+b)) a b = Chain.G a b := by
  rw [← sub_eq_zero, plane_error ha hb, mul_div_cancel₀ _ (add_neg ha hb).ne, sub_self]
  simp

private theorem G_mono {a b c d : ℝ} (ha : a < 0) (hb : b < 0)
    (hc : c < 0) (hd : d < 0) (hac : a ≤ c) (hbd : b ≤ d) :
    Chain.G a b ≤ Chain.G c d := by
  rw [← plane_eq ha hb]
  refine le_trans ?_ (plane_le hc hd (a/(a+b)))
  exact add_le_add (mul_le_mul_of_nonneg_left hac (by positivity))
    (mul_le_mul_of_nonneg_left hbd (by positivity))

private theorem composite_le_sum (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) (x : Ω) :
    composite u v x ≤ (u+v) x := by
  by_cases h : u x = ⊥ ∨ v x = ⊥
  · exact ((composite_bot u v x).mpr h).le.trans bot_le
  obtain ⟨hx,hy⟩ := not_or.mp h
  have ha := EReal.toReal_neg (su x) hx
  have hb := EReal.toReal_neg (sv x) hy
  rw [composite, ite_eq_right h, Pi.add_apply]
  have hu := EReal.coe_toReal (ne_top_of_lt (su x)) hx
  have hv := EReal.coe_toReal (ne_top_of_lt (sv x)) hy
  refine le_trans ?_ (congrArg₂ (· + ·) hu hv).le
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact add_le_of_nonpos_right
    (div_nonpos_of_nonneg_of_nonpos (mul_pos_of_neg_of_neg ha hb).le (add_neg ha hb).le)

private theorem G_upper {a b : ℝ} (ha : a < 0) (hb : b < 0) {c : EReal}
    (hc : (Chain.G a b : EReal) < c) :
    ∃ ε : ℝ, 0 < ε ∧ a+ε < 0 ∧ b+ε < 0 ∧ (Chain.G (a+ε) (b+ε) : EReal) < c := by
  have h (z : ℝ) : Tendsto (fun ε => z + ε) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_add z
  have ht : Tendsto (fun ε => (Chain.G (a+ε) (b+ε) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (Chain.G a b : EReal)) := by
    apply EReal.tendsto_coe.mpr
    exact ((h a).add (h b)).add (((h a).mul (h b)).div ((h a).add (h b)) (add_neg ha hb).ne)
  exact (eventually_mem_nhdsWithin.and (((h a).eventually_lt_const ha).and
    (((h b).eventually_lt_const hb).and (ht.eventually_lt_const hc)))).exists

private theorem composite_upper (hu : Phi k u) (hv : Phi k v) (hs : Phi k (u+v))
    (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) : UpperSemicontinuous (composite u v) := by
  intro x c hc
  by_cases h : u x = ⊥ ∨ v x = ⊥
  · rw [(composite_bot _ _ _).mpr h] at hc
    have hsx : (u+v) x = ⊥ := EReal.add_eq_bot_iff.mpr h
    exact (hs.upper x c (hsx.trans_lt hc)).mono fun y hy =>
      (composite_le_sum su sv y).trans_lt hy
  rw [composite, ite_eq_right h] at hc
  obtain ⟨hx,hy⟩ := not_or.mp h
  obtain ⟨ε,hε,ha,hb,he⟩ := G_upper (EReal.toReal_neg (su x) hx) (EReal.toReal_neg (sv x) hy) hc
  have ha' : u x < ↑((u x).toReal + ε) :=
    (EReal.coe_toReal (hu.noTop _) hx).symm.trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε))
  have hb' : v x < ↑((v x).toReal + ε) :=
    (EReal.coe_toReal (hv.noTop _) hy).symm.trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε))
  filter_upwards [hu.upper x _ ha', hv.upper x _ hb'] with y hu' hv'
  unfold composite
  split
  · exact bot_le.trans_lt he
  next h' =>
    obtain ⟨hyu,hyv⟩ := not_or.mp h'
    refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) he
    apply G_mono (EReal.toReal_neg (su y) hyu) (EReal.toReal_neg (sv y) hyv) ha hb
    · exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hu.noTop _) hyu).trans_le hu'.le)
    · exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (hv.noTop _) hyv).trans_le hv'.le)

private def minorant (u v : FieldOn Ω) (t : ℝ) :=
  (fun x => (↑(1 + (1-t)^2 : ℝ) : EReal) * u x) +
  (fun x => (↑(1 + t^2 : ℝ) : EReal) * v x)

private theorem minorant_value (hu : Phi k u) (hv : Phi k v) (t : ℝ) (x : Ω)
    (hx : u x ≠ ⊥) (hy : v x ≠ ⊥) :
    minorant u v t x = (plane t (u x).toReal (v x).toReal : EReal) := by
  simp only [minorant, Pi.add_apply, plane, EReal.coe_add, EReal.coe_mul,
    EReal.coe_toReal (hu.noTop x) hx, EReal.coe_toReal (hv.noTop x) hy]

private theorem minorant_le (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0)
    (sv : ∀ x, v x < 0) (t : ℝ) (x : Ω) : minorant u v t x ≤ composite u v x := by
  by_cases h : u x = ⊥ ∨ v x = ⊥
  · have he : minorant u v t x = ⊥ := by
      apply EReal.add_eq_bot_iff.mpr
      rcases h with hx|hy
      · left
        dsimp only
        rw [hx, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
      · right
        dsimp only
        rw [hy, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    exact he.le.trans bot_le
  obtain ⟨hx,hy⟩ := not_or.mp h
  rw [minorant_value hu hv t x hx hy, composite, ite_eq_right h, EReal.coe_le_coe_iff]
  exact plane_le (EReal.toReal_neg (su x) hx) (EReal.toReal_neg (sv x) hy) t

/-- At a finite contact with a quadratic test, the supporting linear
combination has the same value and lies below the composite everywhere. -/
theorem composite_phi_on (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) :
    Phi k (composite u v) := by
  have hs := Addition.phi_sum hk hkn hΩ hu hv
  refine ⟨composite_upper hu hv hs su sv, ?_, ?_, ?_⟩
  · exact fun x => ne_top_of_le_ne_top (hs.noTop x) (composite_le_sum su sv x)
  · intro U ho hn
    obtain ⟨x,hx,he⟩ := hs.proper U ho hn
    exact ⟨x,hx,fun h => he (EReal.add_eq_bot_iff.mpr ((composite_bot u v x).mp h))⟩
  rintro x c p A hA ⟨he,hh⟩
  have h : ¬ (u x = ⊥ ∨ v x = ⊥) :=
    fun hx => EReal.coe_ne_bot c (he.symm.trans ((composite_bot u v x).mpr hx))
  obtain ⟨hx,hy⟩ := not_or.mp h
  let t := (u x).toReal / ((u x).toReal + (v x).toReal)
  have ht : Phi k (minorant u v t) :=
    Addition.phi_sum hk hkn hΩ (hu.positive_multiple (t := 1 + (1-t)^2) (by positivity))
      (hv.positive_multiple (t := 1 + t^2) (by positivity))
  apply ht.test x c p A hA
  refine ⟨?_, hh.mono fun y hy' => (minorant_le hu hv su sv t y).trans hy'⟩
  rw [← he, minorant_value hu hv t x hx hy, composite, ite_eq_right h,
    plane_eq (EReal.toReal_neg (su x) hx) (EReal.toReal_neg (sv x) hy)]

theorem composite_phi {u v : FieldOn (Set.univ : Set (Point n))} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) :
    Phi k (composite u v) :=
  composite_phi_on hk hkn isOpen_univ hu hv su sv

end Hessian.Reg
