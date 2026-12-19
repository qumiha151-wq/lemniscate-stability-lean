import SolitonClassification.OneTurn.Triangle

/-! # Five exact tests covering the entire mass range -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


/-- With x=d−a and y=b−d nonnegative, use the nonnegative powers of x
and their products with y. All polynomials in this file have degree ≤ 8.
Lean checks the rational linear combinations as polynomial identities. -/
local macro "close_cell " i:ident j:ident : tactic =>
  `(tactic| linarith only [$i,$j,mul_nonneg $i $j,
    pow_nonneg $i 2,mul_nonneg (pow_nonneg $i 2) $j,
    pow_nonneg $i 3,mul_nonneg (pow_nonneg $i 3) $j,
    pow_nonneg $i 4,mul_nonneg (pow_nonneg $i 4) $j,
    pow_nonneg $i 5,mul_nonneg (pow_nonneg $i 5) $j,
    pow_nonneg $i 6,mul_nonneg (pow_nonneg $i 6) $j,
    pow_nonneg $i 7,mul_nonneg (pow_nonneg $i 7) $j,
    pow_nonneg $i 8])

def row2 : Row := ⟨3.89,1.28,1.08,2.43,0.838,0.62,1.535,2.26⟩

theorem row2_valid : Row.Valid row2 0.355 := by
  constructor <;> norm_num [row2]

theorem row2_good {d : ℝ} (h : 0.355 ≤ d) (e : d ≤ 0.378) :
    Row.Good row2 d := by
  have i := sub_nonneg.mpr h
  have j := sub_nonneg.mpr e
  constructor <;>
    dsimp only [row2,Row.base,Row.turn,Row.mass,Row.gain,fixedCost,massCost,priceFloor,
      offset,uCost,yGain,zCost,bonus,R] <;>
    ring_nf <;> close_cell i j

def row3 : Row := ⟨4.67,1.26,1.09,2.77,0.925,0.62,1.451,2.224⟩

theorem row3_valid : Row.Valid row3 0.378 := by
  constructor <;> norm_num [row3]

theorem row3_good {d : ℝ} (h : 0.378 ≤ d) (e : d ≤ 0.394) :
    Row.Good row3 d := by
  have i := sub_nonneg.mpr h
  have j := sub_nonneg.mpr e
  constructor <;>
    dsimp only [row3,Row.base,Row.turn,Row.mass,Row.gain,fixedCost,massCost,priceFloor,
      offset,uCost,yGain,zCost,bonus,R] <;>
    ring_nf <;> close_cell i j

def row4 : Row := ⟨4.98,1.21,1.12,2.89,1.018,0.70,1.363,2.19⟩

theorem row4_valid : Row.Valid row4 0.394 := by
  constructor <;> norm_num [row4]

theorem row4_good {d : ℝ} (h : 0.394 ≤ d) (e : d ≤ 0.405) :
    Row.Good row4 d := by
  have i := sub_nonneg.mpr h
  have j := sub_nonneg.mpr e
  constructor <;>
    dsimp only [row4,Row.base,Row.turn,Row.mass,Row.gain,fixedCost,massCost,priceFloor,
      offset,uCost,yGain,zCost,bonus,R] <;>
    ring_nf <;> close_cell i j

def row5 : Row := ⟨7.44,1.19,1.11,4.01,1.073,0.70,1.283,2.15⟩

theorem row5_valid : Row.Valid row5 0.405 := by
  constructor <;> norm_num [row5]

theorem row5_good {d : ℝ} (h : 0.405 ≤ d) (e : d ≤ 0.416) :
    Row.Good row5 d := by
  have i := sub_nonneg.mpr h
  have j := sub_nonneg.mpr e
  constructor <;>
    dsimp only [row5,Row.base,Row.turn,Row.mass,Row.gain,fixedCost,massCost,priceFloor,
      offset,uCost,yGain,zCost,bonus,R] <;>
    ring_nf <;> close_cell i j

theorem impossible {d u z Y : ℝ} (o : Obstruction d u z Y) : False := by
  rcases le_total d 0.355 with a|a
  · exact light_rule o a
  rcases le_total d 0.378 with b|b
  · exact Row.rule row2_valid a (row2_good a b) o
  rcases le_total d 0.394 with c|c
  · exact Row.rule row3_valid b (row3_good b c) o
  rcases le_total d 0.405 with e|e
  · exact Row.rule row4_valid c (row4_good c e) o
  exact Row.rule row5_valid e (row5_good e o.cut.le) o

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.row2_good
#print axioms ClosedSimilarity.OneTurn.row3_good
#print axioms ClosedSimilarity.OneTurn.row4_good
#print axioms ClosedSimilarity.OneTurn.row5_good
#print axioms ClosedSimilarity.OneTurn.impossible
