import LengthGrowth.TwoEnds.MaterialArc
import LengthGrowth.ActualFlow.SmoothData

/-! # All spatial orders of positions and speed are jointly continuous along the labels -/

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


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

private theorem clock_positive (t : ℝ) : 0 < loopClock (max t 0) :=
  loopClock_pos (le_max_right _ _)

theorem Transported.futureZ (h : M.Transported j Z) : AllSpace (future (pureZ Z)) :=
  (show AllSpace Z from h.trace.space (h.toSolution.field_space M)).retime
    (future_clock.sub continuous_const)

theorem Solution.clockK (h : M.Solution) : AllSpace (fun t => M.K (loopClock (max t 0))) :=
  AllSpace.of_jet (fun t => h.K_smooth M (clock_positive t))
    (fun n => (h.K_joint M n).retime future_clock clock_positive)

theorem Regular.clockStride (h : M.Regular) :
    AllSpace (fun t _ => M.stride (loopClock (max t 0))) :=
  AllSpace.scalar _ ((h.stride M).comp future_clock)

theorem Aligned.clockAngle (h : M.Aligned j) : AllSpace (future (M.direction j)) :=
  AllSpace.of_step ((h.lift_local M).retime future_clock clock_positive)
    (fun t => h.lift_d M (clock_positive t).le)
    ((h.toRegular.clockStride M).mul (h.toSolution.clockK M))

theorem Transported.futureX (h : M.Transported j Z) : AllSpace (future (M.mx Z)) := by
  have hx : AllSpace (fun t => M.loopX (loopClock (max t 0))) :=
    AllSpace.of_step ((h.toAligned.X_local M).retime future_clock clock_positive)
      (fun t z => (h.toAligned.tangent M (clock_positive t).le z).1)
      ((h.toRegular.clockStride M).mul (h.toAligned.clockAngle M).cos)
  exact (AllSpace.scalar _ future_scale).mul (hx.comp (h.futureZ M))

theorem Transported.futureY (h : M.Transported j Z) : AllSpace (future (M.my Z)) := by
  have hy : AllSpace (fun t => M.loopY (loopClock (max t 0))) :=
    AllSpace.of_step ((h.toAligned.Y_local M).retime future_clock clock_positive)
      (fun t z => (h.toAligned.tangent M (clock_positive t).le z).2)
      ((h.toRegular.clockStride M).mul (h.toAligned.clockAngle M).sin)
  exact (AllSpace.scalar _ future_scale).mul (hy.comp (h.futureZ M))

theorem Transported.futureSpeed (h : M.Transported j Z) : AllSpace (future (M.mv Z)) :=
  ((AllSpace.scalar _ future_scale).mul (h.toRegular.clockStride M)).mul (h.futureZ M).deriv

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.futureX
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.futureY
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.futureSpeed
