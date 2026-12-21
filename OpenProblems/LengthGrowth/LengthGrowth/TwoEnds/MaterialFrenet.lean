import LengthGrowth.TwoEnds.MaterialSpace
import LengthGrowth.ActualFlow.SmoothFrenet

/-! # Recover the speed, tangent and Frenet derivatives without requiring a periodic real angle -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


variable {j : ℤ}

namespace Material

private theorem recover {v k d : ℝ} (hv : 0 < v) (hd : d = v * k) : k = d * v⁻¹ := by
  rw [hd,mul_comm v k,mul_assoc,mul_inv_cancel₀ hv.ne',mul_one]

variable {X Y θ K P S V : ℝ → ℝ → ℝ}
variable (h : Material j X Y θ K P S V)
include h

theorem future_pos : ∀ t z, 0 < future V t z :=
  fun t => h.immersed _ (le_max_right t 0)

theorem future_sq :
    (fun t z => (future V t z)^2) =
      (fun t z => spatialD (future X) t z * spatialD (future X) t z +
                  spatialD (future Y) t z * spatialD (future Y) t z) := by
  funext t z
  obtain ⟨hx,hy⟩ := h.tangent _ (le_max_right t 0) z
  have dx : spatialD (future X) t z = future V t z * Real.cos (future θ t z) := hx.deriv
  have dy : spatialD (future Y) t z = future V t z * Real.sin (future θ t z) := hy.deriv
  rw [dx,dy]
  linear_combination -(future V t z)^2 * Real.cos_sq_add_sin_sq (future θ t z)

theorem future_cos :
    (fun t z => Real.cos (future θ t z)) =
      (fun t z => spatialD (future X) t z * (future V t z)⁻¹) := by
  funext t z
  exact recover (h.future_pos t z) (h.tangent _ (le_max_right t 0) z).1.deriv

theorem future_sin :
    (fun t z => Real.sin (future θ t z)) =
      (fun t z => spatialD (future Y) t z * (future V t z)⁻¹) := by
  funext t z
  exact recover (h.future_pos t z) (h.tangent _ (le_max_right t 0) z).2.deriv

theorem future_k :
    future K = (fun t z =>
      (Real.cos (future θ t z) * spatialD (fun r u => Real.sin (future θ r u)) t z +
        (-1:ℝ) * (Real.sin (future θ t z) * spatialD (fun r u => Real.cos (future θ r u)) t z))
        * (future V t z)⁻¹) := by
  funext t z
  apply recover (h.future_pos t z)
  have hd := h.curvature _ (le_max_right t 0) z
  simp only [spatialD,future,hd.sin.deriv,hd.cos.deriv]
  linear_combination (V (max t 0) z * K (max t 0) z) * Real.cos_sq_add_sin_sq (θ (max t 0) z)

theorem future_first :
    future P = (fun t z => spatialD (future K) t z * (future V t z)⁻¹) := by
  funext t z
  exact recover (h.future_pos t z) (h.first _ (le_max_right t 0) z).deriv

theorem future_second :
    future S = (fun t z => spatialD (future P) t z * (future V t z)⁻¹) := by
  funext t z
  exact recover (h.future_pos t z) (h.second _ (le_max_right t 0) z).deriv

end Material
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Material.future_k
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Material.future_second
