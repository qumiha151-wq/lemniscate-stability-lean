import SolitonClassification.Limits.AnalyticCycle

/-! # Scale and positive arclength speed for the reconstructed solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure ArcData where
  e : ℝ
  y : ℝ
  z : Box
  A : ℝ
  pos : 0<A
  scale : e*A^2=√2
  regular : Regular e y z

def Regular.toArc {e y : ℝ} {z : Box} (r : Regular e y z) : ArcData where
  e := e
  y := y
  z := z
  A := √(√2/e)
  pos := by have := r.small;positivity
  scale := by
    have := r.small
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ r.small.ne']
  regular := r

namespace ArcData
variable (r : ArcData)

theorem ep : 0<r.e := r.regular.small
theorem up (t : ℝ) : 0<u r.z t := lt_of_lt_of_le (by norm_num) (r.regular.first t)
theorem hp (t : ℝ) : 0<h r.z t := lt_of_lt_of_le (by norm_num) (r.regular.second t)

def speed (t : ℝ) := r.A*r.e*lapse r.z t
def arc (t : ℝ) := r.A*r.e*cumulative (lapse r.z) t
def length := r.A*duration r.e r.z

theorem floor (t : ℝ) : r.A*r.e*(1/4)≤r.speed t :=
  mul_le_mul_of_nonneg_left (r.regular.time_floor t) (mul_pos r.pos r.ep).le

theorem speed_pos (t : ℝ) : 0<r.speed t :=
  lt_of_lt_of_le (mul_pos (mul_pos r.pos r.ep) (by norm_num)) (r.floor t)

theorem arc_d (t : ℝ) : HasDerivAt r.arc (r.speed t) t :=
  (cumulative_d (at_c (slowTime r.z)) t).const_mul _

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.speed_pos
#print axioms ClosedSimilarity.Limits.Branch.ArcData.arc_d
