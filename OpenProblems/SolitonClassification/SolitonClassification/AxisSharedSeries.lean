import SolitonClassification.AxisJointSteps

namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Reflected SolitonClassification.Rotating
open SolitonClassification.Rotating.UniversalMajorant
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def filledSeries (h : ℚ) (st : FixedTaylorState) (pad : ℤ) : Box :=
  (evaluateFixedTaylor mesh h st order).map fun z => {z with radius:=z.radius+pad}

def jointFromSeries (h : ℚ) (st : FixedTaylorState) (v w : Box) : Box × Box × Box :=
  (filledSeries h st padding, filledSeries h (columnCoefficients st v order) (10^12),
   filledSeries h (columnCoefficients st w order) (10^12))

def jointStepValue (h : ℚ) (b v w : Box) : Box × Box × Box :=
  jointFromSeries h (computeFixedTaylor mesh (boxFn b) order) v w

theorem Joint.fused {h : ℚ} {b c v ve w we : Box} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hv : columnSmall v) (hw : columnSmall w)
    (check : jointStepValue h b v w=(c,ve,we)) : Joint h b c v ve w we (h:ℝ) :=
  Joint.single hh hb (congrArg Prod.fst check) hv (congrArg (fun p => p.2.1) check)
    hw (congrArg (fun p => p.2.2) check)

theorem Joint.staged {h : ℚ} {b c v ve w we : Box} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hv : columnSmall v) (hw : columnSmall w) (st : FixedTaylorState)
    (series : computeFixedTaylor mesh (boxFn b) order=st)
    (check : jointFromSeries h st v w=(c,ve,we)) : Joint h b c v ve w we (h:ℝ) := by
  apply Joint.fused hh hb hv hw
  simpa only [jointStepValue,series] using check

#print axioms Joint.staged
end ClosedSimilarity.AxisReturn.Sixfold.Tape
