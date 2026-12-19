import SolitonClassification.Limits.CrestWaves

/-! # A polynomial formulation of the reversible phase equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

/-- Coordinates are the two frame loads, reciprocal square root of stress,
and a factor correcting the speed. The parameter is the inverse fast rate. -/
abbrev Box := Wave × Wave × Wave × Wave
def base (y : ℝ) : Box := (0,y • (1:Wave),1,1)
def rev (z : Box) : Box := (-reflect z.1,reflect z.2.1,reflect z.2.2.1,reflect z.2.2.2)

def normal (z : Box) := -z.1*vW-z.2.1*mW^2
def slowTime (z : Box) := z.2.2.1*z.2.2.2
def spinRate (z : Box) := mW^2*normal z*z.2.2.1^2*slowTime z
def xRate (z : Box) := mW^2*slowTime z+z.2.1*spinRate z
def yRate (z : Box) := -vW*slowTime z-z.1*spinRate z
def uRate (z : Box) := (-(1/2):ℝ) • (vW*normal z*z.2.2.1^3*slowTime z)
def correction (z : Box) := ((1/2):ℝ) • (mW*normal z*z.2.2.1^3*z.2.2.2)

def update (z : Box) : Box :=
  (invert (xRate z),invert (yRate z),invert (uRate z),correction z)

def residual (v : (ℝ × ℝ) × Box) : Box :=
  v.2-base v.1.2-v.1.1 • update v.2

theorem residual_zero (y : ℝ) (z : Box) : residual ((0,y),z)=z-base y := by simp [residual]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.residual_zero
