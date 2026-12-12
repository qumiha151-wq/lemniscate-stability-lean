import LengthGrowth.ActualFlow.BellTwin

/-! Columns in the reference variable. For physical slices the first
column is the constant dilation. The last three are the perturbation
and its first two physical derivatives in reference coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


structure BellVars where
  m : ℝ → ℝ
  k : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  w : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ

structure BellControl (L H A Y : ℝ) (u r : BellVars) : Prop where
  len : 1 ≤ L
  pos : 0 ≤ H
  big : 1 ≤ A
  nn : 0 ≤ Y
  small : Y ≤ 1
  m : PairSup L H A u.m r.m
  k : PairSup L H A u.k r.k
  p : PairSup L H A u.p r.p
  q : PairSup L H A u.q r.q
  w : PairSup L H Y u.w r.w
  v : PairSup L H Y u.v r.v
  w₂ : PairSq L H Y u.w r.w
  v₂ : PairSq L H Y u.v r.v
  z : PairSq L H Y u.z r.z

namespace BellVars

variable (u : BellVars)

def poly (x : ℝ) := localQuadratic (u.k x) (u.p x) (u.q x) (u.w x) (u.v x) (u.z x)

def vary (x : ℝ) := -(u.k x) * u.v x + u.p x * u.w x -
    2 * (u.m x * ∫ y in (0:ℝ)..x, (u.q y + u.k y ^ 3)*u.w y)

def quadratic (x : ℝ) := -(u.w x) * u.v x + u.m x * ∫ y in (0:ℝ)..x,
    u.v y ^ 2 - 3 * u.k y ^ 2 * u.w y ^ 2 - 2 * u.k y * u.w y ^ 3 - u.w y ^ 4 / 2

def full (x : ℝ) := u.poly x + u.vary x * u.v x + u.quadratic x * (u.p x + u.v x)

end BellVars

end LengthGrowth.RotatingFront.Rows.Join
