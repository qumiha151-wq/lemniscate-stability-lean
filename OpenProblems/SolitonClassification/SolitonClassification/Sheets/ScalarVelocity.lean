import SolitonClassification.Sheets.LongitudinalSpeed

/-! # A smooth scalar reading of position speed -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
abbrev Reading := ℝ × ℝ × ℝ × ℝ × ℝ
def speedValue (q : Reading) : ℝ :=
  √q.1*(widthTime/(q.1+q.2.2.1))*(q.2.2.2.1*cos q.2.1+q.2.2.2.2*sin q.2.1)

def info (z : Frame) (θ t ε : ℝ) (x : Frame) : Reading :=
  (x.1.2,x.2-z.2,ε*stretch θ x t,readCos θ t,readV θ t)

def velocityAt (z : Frame) (θ t ε : ℝ) (x : Frame) :=
  speedValue (info z θ t ε x)

theorem scalar_speed (z : Frame) (θ t ε : ℝ) {x : Frame} (i : 0<x.1.2) :
    axisRate z.2 x (markedField θ ε x t)=velocityAt z θ t ε x :=
  axis_instant _ _ _ i

theorem zero_velocity (z : Frame) (θ t : ℝ) :
    velocityAt z θ t 0 z=velocityAt z (θ+span) t 0 z := by
  simp [velocityAt,info,speedValue,shift_C]

theorem speed_smooth {w : ℝ} (i : 0<w) (u v : ℝ) :
    ContDiffAt ℝ ∞ speedValue (w,0,0,u,v) := by
  have j := i.ne'
  unfold speedValue
  fun_prop (disch:=simp [j])
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.speed_smooth
