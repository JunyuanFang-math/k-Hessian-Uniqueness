import Hessian.WindowVague
import Hessian.WindowClosure
import Hessian.WindowScale
import Hessian.WindowCompact
import Hessian.WindowTransfer
import Hessian.BallLiouville

/-! The local compactness, scaling and continuity results for Lemmas 4.1
and 4.3. All limits are identified with the constructed Hessian measure. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Reg
open Conditional Zoom
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

theorem zoom_theory (hk : 1 ≤ k) (hn : 2*k ≤ N) :
    Theory (volume : Measure Y) k (realAdmissible k) (realMeasure k) (onBall k) := by
  have hkn : k ≤ N := by omega
  refine ⟨by simpa using hn,fun h => onBall_scale hn h,?_,?_,
    real_homogeneous hk hkn,real_shift hk hkn,real_congr hk⟩
  · intro u μ hu hi hb
    have hi' (i : ℕ) := dyadic_local (fun l => hi l i)
    obtain ⟨p,hp,he,_⟩ := window_select hu hi' (ψ := 0) continuous_zero HasCompactSupport.zero
    obtain ⟨φ,hφ,h⟩ := window_compact hk hkn hp (window_bounds hp hi hb he)
    obtain ⟨f,hf,hl⟩ := window_transfer hp hi he hφ h
    exact ⟨φ,f,hφ,hf,hl⟩
  · intro u μ f hu hl
    obtain ⟨p,hp,ha⟩ := window_limit hu hl
    have hf := window_closure hk hkn hp (dyadic_local hl.lim) ha
    have : IsFiniteMeasureOnCompacts (realMeasure k f) :=
      (space_rules hk hkn).regular (representative_spec hf).1
    exact ⟨hf,inferInstance,window_vague hk hkn hu hl hf⟩

end Hessian.Reg
