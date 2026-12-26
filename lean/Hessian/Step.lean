import Hessian.Growth

/-! Lemmas 3.3 and 3.4. The matrix for the comparison and the two errors
are all computed from a single triple (A,p,Z). The growth, compact
integral estimates and polarized representation are analytic inputs. -/

open MeasureTheory Filter Topology Metric Set Matrix
open Hessian.Descent Hessian.MatrixPart Hessian.Error Hessian.Divergence
noncomputable section
namespace Hessian.Step
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ ι

/-- The growth estimate (3.4) as used in Lemma 3.4, with both error densities divided by d. -/
theorem normalized [Nonempty ι] {B : ι → ι → X → ℝ} {a e g : X → ℝ} {r R : ℝ} {d : ℕ}
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (he : Continuous e)
    (ha0 : ∀ x, 0 ≤ a x) (he0 : ∀ x, 0 ≤ e x)
    (ht : ∀ x, Growth.trace B x = d * a x)
    (hg : ∀ x, Growth.divNorm B x = d * g x)
    (hform : ∀ x, ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ w) ≤ a x + d * e x)
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in closedBall (0 : X) r, a x) ≤ r ^ d * ((∫ x in closedBall (0 : X) R, a x) / R^d) +
       d * ((∫ x in closedBall (0 : X) R, e x) + R * ∫ x in closedBall (0 : X) R, g x) := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hf := Growth.matrix_growth (B := B) (e := fun x => d * e x)
    hB (continuous_const.mul he) (fun x _ => (ht x).symm ▸ mul_nonneg hdp.le (ha0 x))
    (fun x _ => mul_nonneg hdp.le (he0 x))
    (fun x _ w hw => by rw [ht, mul_div_cancel_left₀ _ hdp.ne']; exact hform x w hw)
    hdp hr hrR
  simp_rw [ht, hg, integral_const_mul, Real.rpow_natCast, div_pow] at hf
  apply le_of_mul_le_mul_left _ hdp
  refine hf.trans_eq ?_
  ring

local notation "J" => Unit ⊕ ι
local notation "Y" => EuclideanSpace ℝ (Unit ⊕ ι)

/-- Order j=i+1. The data are the Hessian of Z, the numerator p, and Z
itself. The polarization is required for their actual differentiated B. -/
structure Data (ι : Type*) [Fintype ι] [DecidableEq ι] where
  A : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ
  p : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → Unit ⊕ ι → ℝ
  Z : ℕ → EuclideanSpace ℝ (Unit ⊕ ι) → ℝ
  ca : ∀ m, Continuous (A m)
  cp : ∀ m, Continuous (p m)
  cz : ∀ m, Continuous (Z m)
  hz : ∀ m x, Z m x < 0
  anti : Antitone Z

namespace Data
variable (T : Data ι)

def E (j m : ℕ) (x : Y) := energy (T.A m x) (T.p m x) (T.Z m x) j
def B (j m : ℕ) (l s : J) (x : Y) := scaled (T.A m x) (T.p m x) (T.Z m x) j l s
def D (j m : ℕ) := columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) (T.B j m)
def err (j m : ℕ) (x : Y) := error (T.A m x) (T.p m x) (T.Z m x) j
def divErr (j m : ℕ) (x : Y) := density (T.D j m x) j

omit [DecidableEq ι] in
theorem gap_eq {i : ℕ} (hi : i < Fintype.card ι) :
    gap (Unit ⊕ ι) (i+1) = ((Fintype.card (Unit ⊕ ι) - (i+1) : ℕ) : ℝ) := by
  have h : i+1 ≤ Fintype.card (Unit ⊕ ι) := by rw [Fintype.card_sum, Fintype.card_unit]; omega
  rw [Nat.cast_sub h]
  rfl

theorem lower_cone {j : ℕ} {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (h : A ∈ closure {M | cone (j+1) M}) : A ∈ closure {M | cone j M} :=
  closure_mono (s := {M | cone (j+1) M}) (t := {M | cone j M})
    (fun _ hb => ⟨hb.1, fun i hi => hb.2 i (hi.trans (Nat.le_succ _))⟩) h

theorem radial {i : ℕ} (hi : i < Fintype.card ι)
    (hc : ∀ m x, T.A m x ∈ closure {M | cone (i+2) M})
    (hb : ∀ m l s, ContDiff ℝ 1 (T.B (i+1) m l s))
    {p : ℕ}
    (hu : ∃ C : ℝ, ∀ m R, 1 ≤ R → mass volume (closedBall 0) (T.E i) m R ≤ C * R ^ p) :
    RadialData (Fintype.card (Unit ⊕ ι) - (i+1)) p
      (mass volume (closedBall 0) (T.E i)) (mass volume (closedBall 0) (T.err (i+1)))
      (mass volume (closedBall 0) (T.divErr (i+1))) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hi)
  have hdim : i+1 < Fintype.card (Unit ⊕ ι) := by rw [Fintype.card_sum, Fintype.card_unit]; omega
  have hd := Nat.sub_pos_of_lt hdim
  have hgap := zero_lt_one.trans_le (gap_ge_one hdim)
  have ha (m : ℕ) (x : Y) : 0 ≤ T.E i m x := energy_nonneg _ _ _ (lower_cone (hc m x))
  have he (m : ℕ) (x : Y) : 0 ≤ T.err (i+1) m x := error_nonneg _ _ _ _ hdim
  refine ⟨fun m r _ => ⟨setIntegral_nonneg measurableSet_closedBall (fun x _ => ha m x),
    setIntegral_nonneg measurableSet_closedBall (fun x _ => he m x),
    setIntegral_nonneg measurableSet_closedBall (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hgap.le)⟩,
    ?_, hu⟩
  intro m r R hr hrR
  refine normalized (hb m) (continuous_error (T.ca m) (T.cp m) (T.cz m) (fun x => (T.hz m x).ne) _)
    (ha m) (he m) ?_ ?_ ?_ hd hr hrR
  · intro x
    rw [← gap_eq hi]
    exact scaled_trace (closure_symmetric (hc m x)) (T.p m x) (T.Z m x) i
  · intro x
    rw [← gap_eq hi, divErr, density_eq_norm, mul_div_cancel₀ _ hgap.ne']
    rfl
  · intro x w hw
    rw [← gap_eq hi]
    exact radial_upper (closure_symmetric (hc m x)) (T.p m x) w (T.Z m x) i hi hw

/-- Inputs for one step. The uniform bounds are (3.20), local masses
from (2.5), and (3.18) for the two relevant orders if j ≥ 2. -/
structure Bounds (i : ℕ) : Prop where
  dim : i < Fintype.card ι
  cone_mem : ∀ m x, T.A m x ∈ closure {M | cone (i+2) M}
  smooth : ∀ m l s, ContDiff ℝ 1 (T.B (i+1) m l s)
  div : ∀ m x, Polarized (T.A m x) (T.p m x) (T.Z m x) (i+1) (T.D (i+1) m x)
  growth : ∃ C : ℝ, ∀ m R, 1 ≤ R →
    mass volume (closedBall 0) (T.E i) m R ≤ C * R ^ (Fintype.card (Unit ⊕ ι) - 2*(i+1))
  compact : ∀ R > 0, ∃ C : ℝ, ∀ m,
    (∫ x in closedBall 0 R, T.E (i+1) m x) ≤ C ∧
    (∫ x in closedBall 0 R, sigma (T.A m x) (i+1)) ≤ C ∧
    (0 < i → (∫ x in closedBall 0 R, weight (T.A m x) (T.p m x) (i-1)) ≤ C)

theorem products {i : ℕ} (b : T.Bounds i) {R : ℝ} (hR : 0 < R) :
    let S := fun (L : ℝ) m => {x | -L ≤ T.Z m x}
    ProductBound 2 (volume.restrict (closedBall 0 R)) S (T.E (i+1)) (T.err (i+1)) ∧
    ProductBound 1 (volume.restrict (closedBall 0 R)) S (T.E (i+1)) (T.divErr (i+1)) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt b.dim)
  have hk := isCompact_closedBall (0 : Y) R
  have hne : (closedBall (0 : Y) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨C, hC⟩ := b.compact R hR
  have hi := b.dim
  have hd : i+1 < Fintype.card (Unit ⊕ ι) := by rw [Fintype.card_sum, Fintype.card_unit]; omega
  constructor
  · cases i with
    | zero =>
      exact spectral_first_compact T.A T.p T.Z hk T.ca T.cp T.cz T.hz b.cone_mem
        (C := C) (fun m => (hC m).1)
    | succ l =>
      exact spectral_compact T.A T.p T.Z l hi hk measurableSet_closedBall hne T.ca T.cp T.cz
        T.hz T.anti b.cone_mem (C₁ := C) (C₂ := C) (fun m => (hC m).1)
        (fun m => (hC m).2.2 (Nat.succ_pos l))
  · exact divergence_compact T.A T.p (T.D (i+1)) T.Z _ hd hk measurableSet_closedBall hne
      T.ca T.cp (fun m => Flux.continuous_columnDiv (b.smooth m)) T.cz T.hz T.anti b.div
      (C₁ := C) (C₂ := C) (fun m => (hC m).1) (fun m => (hC m).2.1)

/-- Combined error estimates and growth step, used by integralDescent. -/
theorem inputs {i : ℕ} (b : T.Bounds i) :
    ∃ e g : ℕ → Y → ℝ,
    RadialData (Fintype.card (Unit ⊕ ι)-(i+1)) (Fintype.card (Unit ⊕ ι)-2*(i+1))
      (mass volume (closedBall 0) (T.E i)) (mass volume (closedBall 0) e)
      (mass volume (closedBall 0) g) ∧
    ∀ R > 0, let S := fun (L : ℝ) m => {x | -L ≤ T.Z m x}
      ProductBound 2 (volume.restrict (closedBall 0 R)) S (T.E (i+1)) e ∧
      ProductBound 1 (volume.restrict (closedBall 0 R)) S (T.E (i+1)) g :=
  ⟨_, _, T.radial b.dim b.cone_mem b.smooth b.growth, fun _ hR => T.products b hR⟩

/-- Lemma 3.4 on every ball, assuming (3.15) and the inputs above. -/
theorem lower_decay {i : ℕ} (b : T.Bounds i)
    (hlow : ∀ R > 0, ∀ L ≥ (1 : ℝ), Tendsto (fun m =>
       ∫ x in {x | -L ≤ T.Z m x}, T.E (i+1) m x ∂(volume.restrict (closedBall 0 R)))
       atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m => ∫ x in closedBall 0 r, T.E i m x) atTop (𝓝 0) := by
  obtain ⟨e, g, h, hp⟩ := T.inputs b
  have hi := b.dim
  have hs (L : ℝ) (m : ℕ) : MeasurableSet {x | -L ≤ T.Z m x} :=
    (isClosed_le continuous_const (T.cz m)).measurableSet
  refine h.vanish (by rw [Fintype.card_sum, Fintype.card_unit]; omega) ?_ hr
  intro R hR
  exact ⟨((hp R hR).1.split hs).vanish (hlow R hR),
    ((hp R hR).2.split hs).vanish (hlow R hR)⟩

/-- Coordinates of DU - (U / (U + V)) D(U+V) in the Euclidean metric. -/
def numerator (u v : Y → ℝ) (x : Y) : J → ℝ :=
  ((InnerProductSpace.toDual ℝ Y).symm
    (fderiv ℝ u x - (u x / (u x + v x)) • fderiv ℝ (u+v) x)).ofLp

theorem zero_energy {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (u v : Y → ℝ) (x : Y) :
    energy A (numerator u v x) (u x + v x) 0 = quotientEnergy u v x := by
  let p := numerator u v x
  have ht : newtonForm A p 0 = p ⬝ᵥ p := by
    obtain ⟨U,a,r,b,y,hU,_,hp,he⟩ := adapted A p hs
    rw [← rotate_form hU, ← rotate_dot hU, hp, he, newtonForm_arrow, axis_dot]
    simp [E_one]
  rw [energy, ht, quotientEnergy]
  congr 1
  let L := fderiv ℝ u x - (u x / (u x + v x)) • fderiv ℝ (u+v) x
  let y := (InnerProductSpace.toDual ℝ Y).symm L
  change y.ofLp ⬝ᵥ y.ofLp = ‖L‖ ^ 2
  have hyy : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, dotProduct, sq]
  exact hyy.trans (congrArg (· ^ 2) ((InnerProductSpace.toDual ℝ Y).symm.norm_map L))

/-- Proportionality using one family of Newton tensors at all orders.
No two-ball or error-integral estimate is a premise of this theorem. -/
theorem proportional {k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ Fintype.card (Unit ⊕ ι))
    (hb : ∀ i < k-1, T.Bounds i)
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {ν : ℕ → Measure Y} [∀ m, IsFiniteMeasureOnCompacts (ν m)]
    {u v : ℕ → Y → ℝ} {U W : Y → ℝ}
    (hU : Measurable U) (hW : Measurable W)
    (hs : ∀ m, ContDiff ℝ 1 (u m) ∧ ContDiff ℝ 1 (v m))
    (hneg : ∀ m x, u m x < 0 ∧ v m x < 0)
    (hz : T.Z = fun m x => u m x + v m x)
    (hl : ∀ᵐ x ∂volume, U x < 0 ∧ W x < 0 ∧
      Tendsto (fun m => u m x) atTop (𝓝 (U x)) ∧
      Tendsto (fun m => v m x) atTop (𝓝 (W x)))
    (hupper : ∀ S : Set Y, IsCompact S → ∀ ε : ℝ, μ.real S < ε →
      ∀ᶠ m in atTop, (ν m).real S < ε)
    (hpoles : ∀ᵐ x ∂μ, Tendsto (fun m => T.Z m x) atTop atBot)
    (hdom : ∀ m, ∀ S : Set Y, IsCompact S →
        2 * (∫ x in S, T.E (k-1) m x) ≤ (ν m).real S)
    (hp : ∀ m, T.p m = numerator (u m) (v m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, U x = c * W x := by
  have hanti := T.anti
  rw [hz] at hanti hpoles
  refine Descent.proportional hk hn T.E hU hW hs hneg hanti hl hupper hpoles ?_ hdom ?_ ?_
  · intro i hi m R _
    refine ⟨(continuous_energy (T.ca m) (T.cp m) (T.cz m)
      (fun x => (T.hz m x).ne) i).continuousOn.integrableOn_compact (isCompact_closedBall _ _),
      Eventually.of_forall ?_⟩
    intro x
    apply energy_nonneg
    cases i with
    | zero => exact lower_cone ((hb 0 (by omega)).cone_mem m x)
    | succ l => exact (hb l (by omega)).cone_mem m x
  · intro i hi
    have h := T.inputs (hb i hi)
    rw [hz] at h
    exact h
  · intro m x
    rw [E, hp, hz, zero_energy (closure_symmetric ((hb 0 (by omega)).cone_mem m x)), quotientEnergy_eq (hs m).1 (hs m).2
      (fun y => (add_neg (hneg m y).1 (hneg m y).2).ne)]

end Data

omit [DecidableEq ι] in
/-- The last passage in Lemma 3.1 for the subharmonic representatives.
The averages use the volume representatives. Their limits can be −∞. -/
theorem representatives {u v : X → ℝ} {U V : X → EReal}
    (hu : ∀ x, Tendsto (fun r : ℝ => ((⨍ y in ball x r, u y : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (U x)))
    (hv : ∀ x, Tendsto (fun r : ℝ => ((⨍ y in ball x r, v y : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (V x)))
    (hae : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, u x = c * v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, U x = (c : EReal) * V x := by
  obtain ⟨c, hc, he⟩ := hae
  refine ⟨c, hc, fun x => tendsto_nhds_unique (hu x) ?_⟩
  apply (EReal.Tendsto.const_mul (a := (c : EReal)) (hv x)
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).congr'
  refine Eventually.of_forall fun r => ?_
  have heq := average_congr (μ := volume.restrict (ball x r)) (ae_restrict_of_ae he)
  dsimp only
  rw [heq, average_const_mul, EReal.coe_mul]

end Hessian.Step
