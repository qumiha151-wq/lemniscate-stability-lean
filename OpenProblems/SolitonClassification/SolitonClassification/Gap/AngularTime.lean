import SolitonClassification.Gap.SelectDirection

/-! # The signed angular parameter and rescaled coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def U (t : ℝ) := -3*s.Ψ t
def vU (t : ℝ) := -3*s.vψ t
def aX (t : ℝ) := s.ν*s.X t
def aY (t : ℝ) := s.ν*s.Y t
def fX (t : ℝ) := s.ν*s.vx t/s.vU t
def fY (t : ℝ) := s.ν*s.vy t/s.vU t

theorem U_d (t : ℝ) : HasDerivAt s.U (s.σ t*s.vU t) t := by
  rw [vU,mul_left_comm]
  exact (s.Ψ_d t).const_mul _

theorem U_inc : s.U s.l-s.U 0= -3*s.α := by rw [U,U,←mul_sub,s.Ψ_inc]

theorem aX_period : Function.Periodic s.aX s.l := fun t => by rw [aX,aX,s.X_period t]

theorem aY_period : Function.Periodic s.aY s.l := fun t => by rw [aY,aY,s.Y_period t]

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem vU_ne (t : ℝ) : s.vU t≠0 := by
  have h := d.positive t
  unfold Support.pace at h
  exact mul_ne_zero (by norm_num) (right_ne_zero_of_mul h.ne')

theorem aX_d (t : ℝ) : HasDerivAt s.aX (s.σ t*s.vU t*s.fX t) t := by
  rw [Support.fX,mul_assoc,mul_div_cancel₀ _ (d.vU_ne _),mul_left_comm]
  exact (s.X_d t).const_mul _

theorem aY_d (t : ℝ) : HasDerivAt s.aY (s.σ t*s.vU t*s.fY t) t := by
  rw [Support.fY,mul_assoc,mul_div_cancel₀ _ (d.vU_ne _),mul_left_comm]
  exact (s.Y_d t).const_mul _

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.aX_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.aY_d
