import LengthGrowth.Barrier.Profile

/-! # An affine multiplier and one cosine polynomial separate the profile zeros -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

set_option exponentiation.threshold 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def alpha : List ℤ := [14056182 * 2^106,15820317 * 2^106]
def beta : List ℤ := ([
  2789357,2631571,-2079024,1175919,-123311,-693039,909727,-474654,-244624,683684,-506805,
  -107603,596338,-500616,-93222,599481,-497853,-107394,562219,-380121,-183151,438768,
  -131765,-260088,224625,91001,-195614,15605,109707,-49816,-17240,19156,-28030,
  29268,16150,-49651,20766,29111,-41030,9705,26624,-31219,3984,22489,
  -21475,-491,16896,-12958,-2349,11470,-7542,-2387,7781,-4733,-2269,
  5831,-2897,-2599,4460,-1230,-2739,3029,-71,-2330,1828,390,
  -1718,1079,446,-1209,676,375,-870,460,316,-662,306,
  298,-506,164,284,-357,52,242,-228,-11,185,-137,
  -34,134,-82,-39] : List ℤ).map (· * 2^106)

theorem alpha_light : Light alpha := by decide +kernel
theorem beta_light : Light beta := by decide +kernel

def defect : ℤ := val alpha * val Data.core.p + val beta * val Data.core.k - Q*Q

/-- One integer inequality, applied simultaneously at all points of the arc. -/
theorem separation_check : digit high (width+width) defect * 10^8 ≤ grid^4 := by
  decide +kernel

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.separation_check
