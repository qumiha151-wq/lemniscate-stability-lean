import SolitonClassification.Gap.NoSignChange

/-! # The small error in the angular speed is small even relative to the signed speed. -/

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

theorem rad_err (t : ℝ) : s.rad t*s.err t≤s.cap*s.ν := by
  have i := s.νp
  have j := s.rp t
  have v := budget_pos
  have a := s.ep
  have h := s.hp t
  rw [err,cap,←s.eq,show separation s.p=s.ε/s.ν^3 from rfl]
  field_simp
  calc
    _ = s.ν*(s.ν*s.height t) := by ring
    _ ≤ _ := by
      have := s.low t
      have := s.vh t
      gcongr

theorem cap_pos : 0<s.cap := (s.err_pos 0).trans_le (s.err_le 0)
end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d

theorem relative (t : ℝ) :
    s.err t*s.height t≤160*s.cap* |s.Y t| := by
  have i := mul_le_mul_of_nonneg_left (d.vertical t) (s.err_pos t).le
  have j := mul_le_mul_of_nonneg_right (s.rad_err t) (abs_nonneg (s.Y t))
  apply le_of_mul_le_mul_left _ s.νp
  linarith only [i,j]

theorem rate (t : ℝ) : |s.vψ t+s.Y t/3|≤320*s.cap* |s.Y t| := by
  linarith only [s.angle_error t,d.relative t]

theorem precise_angle (t : ℝ) : |s.vψ t+s.Y t/3|≤ |s.Y t|/12 := by
  apply (d.rate t).trans
  linarith only [mul_le_mul_of_nonneg_right d.tiny (abs_nonneg (s.Y t)),abs_nonneg (s.Y t)]

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.relative
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.rate
