import LengthGrowth.TwoEnds.CenterCurvature

/-! # The initial closure constraints hold for the actual continuous curvature -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem start_right (x : Sources) :
    D.joined x 0 =ᵐ[endMeasure l] Closing.actual a m l (D.U.data x) := by
  have e : OnArm l ((D.U.J 0 x).1) := by
    have h : OnArm (lengthAt l a.w 0) ((D.U.J 0 x).1) :=
      D.right.P.on D.lengths.1 D.right.speed.le x le_rfl
    simpa [lengthAt] using h
  filter_upwards [e.1 0,ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h hs
  rw [D.joined_pos x _ hs.1.le,Closing.actual,joinedCut,if_pos hs.1.le,if_pos hs.1.le]
  change truncated a (lengthAt l a.w 0) s +
      1 * exp (-η*0) * row ((D.U.J 0 x).1) 0 s =
    truncated a l s + (((D.U.J 0 x).1 0) s).re
  rw [h]
  simp [lengthAt]

theorem start_left (x : Sources) :
    (fun s => D.joined x 0 (-s)) =ᵐ[endMeasure m]
      (fun s => Closing.actual a m l (D.U.data x) (-s)) := by
  have e : OnArm m ((D.U.J 0 x).2) := by
    have h : OnArm (lengthAt m a.w 0) ((D.U.J 0 x).2) :=
      D.left.P.on D.lengths.2 D.left.speed.le x le_rfl
    simpa [lengthAt] using h
  filter_upwards [e.1 0,ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h hs
  have i := not_le.mpr (neg_neg_of_pos hs.1)
  rw [D.joined_neg x le_rfl hs.1.le,Closing.actual,joinedCut,if_neg i,if_neg i,neg_neg]
  change -(truncated a (lengthAt m a.w 0) s +
      (-1) * exp (-η*0) * row ((D.U.J 0 x).2) 0 s) =
    -truncated a m s + (((D.U.J 0 x).2 0) s).re
  rw [h]
  simp [lengthAt,add_comm]

theorem Solution.matched (e : D.Solution x) : Matched n m l (D.joined x 0) :=
  e.coupled.fixed.closure D.U (zero_le_one.trans D.lengths.1) (zero_le_one.trans D.lengths.2)
    (D.start_right x) (D.start_left x)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.start_right
#print axioms LengthGrowth.TwoEnds.Motion.System.start_left
#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.matched
