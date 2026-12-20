import SolitonClassification.Gap.SupportData

/-! # A single size variable for both load components, uniformly controlled by stress. -/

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

def height (t : ℝ) := 1+|s.A.x t|+|s.A.y t|

theorem one_height (t : ℝ) : 1≤s.height t := by
  unfold height
  linarith [abs_nonneg (s.A.x t),abs_nonneg (s.A.y t)]

theorem hp (t : ℝ) : 0<s.height t := zero_lt_one.trans_le (s.one_height t)

theorem x_le (t : ℝ) : |s.A.x t|≤s.height t := by
  unfold height
  linarith [abs_nonneg (s.A.y t)]

theorem y_le (t : ℝ) : |s.A.y t|≤s.height t := by
  unfold height
  linarith [abs_nonneg (s.A.x t)]

end Support

open Exponential

def ceiling := 1+4*Circuit.universal

theorem ceiling_one : 1≤ceiling := by
  unfold ceiling
  linarith [Circuit.universal_large]

theorem ceiling_pos : 0<ceiling := zero_lt_one.trans_le ceiling_one

namespace Support
variable (s : Support)

theorem rh (t : ℝ) : s.rad t*s.height t≤ceiling := by
  obtain ⟨x,y⟩ := s.active t
  rw [abs_mul,abs_of_pos (s.rp t)] at x y
  unfold height ceiling
  linarith only [x,y,s.high t]

theorem vh (t : ℝ) : s.ν*s.height t≤ceiling :=
  (mul_le_mul_of_nonneg_right (s.low t) (s.hp t).le).trans (s.rh t)

theorem wp (t : ℝ) : 0<s.A.w t := s.g.live t

theorem wh (t : ℝ) : s.A.w t*s.height t^2≤ceiling^2 := by
  rw [←s.eq,←mul_pow]
  exact pow_le_pow_left₀ (mul_pos (s.rp t) (s.hp t)).le (s.rh _) 2

theorem vh_error (t : ℝ) :
    s.ε/s.A.w t*s.height t≤separation s.p*ceiling := by
  have j := s.vh t
  have k : s.ν^2≤s.A.w t := by rw [←s.eq];exact pow_le_pow_left₀ s.νp.le (s.low _) _
  have a := s.wp t
  have b := s.νp
  have c := s.ep
  have d := s.hp t
  change _≤s.ε/s.ν^3*ceiling
  field_simp
  calc
    _ = s.ν^2*(s.ν*s.height t) := by ring
    _ ≤ _ := by gcongr

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.wh
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.vh_error
