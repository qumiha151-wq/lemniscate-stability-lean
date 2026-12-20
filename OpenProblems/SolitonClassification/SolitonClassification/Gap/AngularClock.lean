import SolitonClassification.Gap.SingleOrientation

/-! # No zero turns and a positive comparison clock with prescribed total advance. -/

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

def meter (t : ℝ) := 60*s.ν*s.X t+320*ceiling*s.dial t
def price (t : ℝ) := 60*s.ν*s.vx t+320*ceiling*s.pace t

theorem meter_d (t : ℝ) : HasDerivAt s.meter (s.σ t*s.price t) t := by
  apply (((s.X_d t).const_mul (60*s.ν)).add
    ((s.dial_d t).const_mul (320*ceiling))).congr_deriv
  rw [price];ring

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d

theorem strictly : StrictMono s.dial := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(s.dial_d t).deriv]
  exact mul_pos (s.sp t) (d.positive t)

theorem nonzero : s.α≠0 := by
  apply abs_pos.mp
  rw [←s.dial_inc]
  exact abs_pos.mpr (sub_ne_zero.mpr (d.strictly s.lp).ne')

theorem advance : s.meter s.l-s.meter 0=320*ceiling* |s.α| := by
  have e := s.X_period 0
  rw [zero_add] at e
  rw [Support.meter,Support.meter,e,←s.dial_inc,abs_of_pos (sub_pos.mpr (d.strictly s.lp))]
  ring

theorem first (t : ℝ) : s.height t^2≤60*s.vx t+40*s.Y t^2 := by
  have i := (abs_le.mp (d.vx t)).1
  rw [meanX] at i
  have j := mul_le_mul_of_nonneg_right (d.e t) (sq_nonneg (s.height t))
  have w := d.below t
  rw [Support.sumSq] at w
  linarith only [i,j,w,mul_le_mul_of_nonneg_right d.dilation γ_pos.le,
    sq_nonneg (s.X t),sq_nonneg (s.Y t),γ_pos]

theorem controls (t : ℝ) : s.ν*s.height t^2≤s.price t := by
  have v := mul_le_mul (d.y t) (d.pace t) (abs_nonneg _) (mul_pos two_pos (s.hp t)).le
  rw [←sq,sq_abs] at v
  rw [Support.price]
  linarith only [mul_le_mul_of_nonneg_left (d.first t) s.νp.le,
    mul_le_mul_of_nonneg_left v s.νp.le,
    mul_le_mul_of_nonneg_right (s.vh t) (d.positive t).le]

theorem measured (t : ℝ) : 0<s.price t :=
  (mul_pos s.νp (sq_pos_of_pos (s.hp t))).trans_le (d.controls t)

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.advance
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.controls
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.nonzero
