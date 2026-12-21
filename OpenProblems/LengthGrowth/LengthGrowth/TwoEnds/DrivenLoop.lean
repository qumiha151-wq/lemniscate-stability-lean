import LengthGrowth.TwoEnds.PhysicalDouble
import LengthGrowth.ActualFlow.LoopMetric

/-! # Closed physical immersions with prescribed signed turn and explicit tangential motion -/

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

structure DrivenLoop (j : ℤ) (X Y θ K A : ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < v t
  closed : ∀ t, 0 ≤ t → Function.Periodic (X t) 4 ∧ Function.Periodic (Y t) 4
  turn : ∀ t, 0 ≤ t → ∀ z, θ t (z+4) = θ t z + j*(2*Real.pi)
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (X t) ∧ ContDiff ℝ ∞ (Y t) ∧
    ContDiff ℝ ∞ (θ t) ∧ ContDiff ℝ ∞ (K t)
  tangent : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (X t) (v t * Real.cos (θ t z)) z ∧
    HasDerivAt (Y t) (v t * Real.sin (θ t z)) z
  curvature : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (θ t) (v t * K t z) z
  rate : ∀ t, 0 ≤ t → ∀ z,
    HasDerivAt (fun r => X r z)
      (elasticTerm (v t) (K t) z * Real.sin (θ t z) + A t z * Real.cos (θ t z)) t ∧
    HasDerivAt (fun r => Y r z)
      (-elasticTerm (v t) (K t) z * Real.cos (θ t z) + A t z * Real.sin (θ t z)) t

namespace DrivenLoop
variable {X Y θ K A : ℝ → ℝ → ℝ} {v : ℝ → ℝ} (h : DrivenLoop j X Y θ K A v)
include h

theorem speed (ht : 0 ≤ t) (z : ℝ) :
    Real.sqrt ((deriv (X t) z)^2 + (deriv (Y t) z)^2) = v t := by
  obtain ⟨hx,hy⟩ := h.tangent t ht z
  rw [hx.deriv,hy.deriv,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
      Real.sqrt_sq (h.pos t ht).le]

theorem length (ht : 0 ≤ t) : planeLength (X t) (Y t) = 4*v t := by
  unfold planeLength
  simp_rw [h.speed ht]
  simp [intervalIntegral.integral_const]

theorem normal_rate (ht : 0 ≤ t) (z : ℝ) :
    -Real.sin (θ t z) * deriv (fun r => X r z) t +
     Real.cos (θ t z) * deriv (fun r => Y r z) t = -elasticTerm (v t) (K t) z := by
  obtain ⟨hx,hy⟩ := h.rate t ht z
  rw [hx.deriv,hy.deriv]
  linear_combination -elasticTerm (v t) (K t) z * Real.sin_sq_add_cos_sq (θ t z)

end DrivenLoop


namespace Data
variable (M : Data)

theorem Aligned.physical (h : M.Aligned j) :
    DrivenLoop j M.pathX M.pathY (M.direction j) M.physicalK M.slide M.pace := by
  constructor
  · exact fun t _ => mul_pos (loopScale_pos t) (h.toRegular.stride_pos M _)
  · intro t _
    obtain ⟨p,q⟩ := M.closed (loopClock t)
    exact ⟨fun z => congrArg (loopScale t * ·) (p z),fun z => congrArg (loopScale t * ·) (q z)⟩
  · exact fun _ _ z => M.lift_shift _ _ z
  · intro t ht
    have hs := loopClock_pos ht
    obtain ⟨p,q⟩ := h.smooth M hs
    exact ⟨contDiff_const.mul p,contDiff_const.mul q,h.lift_smooth M hs,
      contDiff_const.mul (h.toSolution.K_smooth M hs)⟩
  · intro t ht z
    obtain ⟨p,q⟩ := h.tangent M (loopClock_pos ht).le z
    exact ⟨(p.const_mul (loopScale t)).congr_deriv (mul_assoc _ _ _).symm,
      (q.const_mul (loopScale t)).congr_deriv (mul_assoc _ _ _).symm⟩
  · intro t ht z
    apply (h.lift_d M (loopClock_pos ht).le z).congr_deriv
    unfold pace physicalK
    have hp := loopScale_pos t
    field_simp
  · exact fun _ ht => h.physical_rate M ht

theorem Aligned.loop_length (h : M.Aligned j) (ht : 0 ≤ t) :
    planeLength (M.pathX t) (M.pathY t) = 2 * loopScale t * M.width (loopClock t) := by
  rw [(h.physical M).length ht,pace,stride]
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.physical
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.loop_length
