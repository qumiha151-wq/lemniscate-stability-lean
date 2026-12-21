import LengthGrowth.TwoEnds.EndVariation

/-! # Signed formulas for both linearized endpoint speeds -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

def velocities (a : Profile) (l m : ℝ) (d : Paths) : ℝ × ℝ :=
  ((gamma a l d.1).re,-(gamma a m d.2).re)

theorem reverse_anchored (u v : ℝ → ℝ) (s : ℝ) :
    anchoredVariation (reverseK u) (reverseV v) s = anchoredVariation u v (-s) := by
  rw [anchoredVariation,anchoredVariation,reflect_variation,reverse_first,reverse_second]
  simp only [reverseK,reverseV,neg_zero]
  ring

theorem signed_velocities (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {f : Paths} (p : Represents l f.1 v) (q : Represents m f.2 (reverseV v))
    (b : deriv v l = 0) (c : deriv v (-m) = 0) :
    velocities a l m f =
      (-anchoredVariation (joinedCut a m l) v l,anchoredVariation (joinedCut a m l) v (-m)) := by
  have e : deriv (reverseV v) m = 0 := by rw [reverse_second,reverseK,c,neg_zero]
  rw [velocities,gamma_end h hl p b,gamma_end h hm q e,
    Complex.ofReal_re,Complex.ofReal_re,neg_neg,
    agree_variation (agree_pos h hm hl) _ (zero_le_one.trans hl),
    ← reverse_anchored,reverse_cut h hm hl,agree_variation (agree_pos h hl hm) _ (zero_le_one.trans hm)]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.reverse_anchored
#print axioms LengthGrowth.TwoEnds.Motion.signed_velocities
