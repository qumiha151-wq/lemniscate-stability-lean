import LengthGrowth.TwoEnds.ReducedRate

/-! # Endpoint evaluation of the combined primitive and its center trace -/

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

open Grid Arc
namespace Green
variable {P : Panel} {F : Frame} {ξ ε h p q r y c b z j κ : ℝ}

variable {H U Q R W G D : ℝ → ℝ}

theorem outer (P : Panel) (F : Frame) (ξ t h q : ℝ) (v : P.Zt F t 1 = 0)
    (u : sin (ξ*P.Z F t 1) = 0) :
    endTerm P F ξ t 1 h 0 q 0 = 0 := by
  simp [endTerm,Panel.transfer,v,flux,Panel.pulse,u]

theorem center (A B : Panel) (F : Frame) (ξ t h p q r : ℝ)
    (a : A.sign = 1) (b : B.sign = -1)
    (v : A.Z F t 0 = B.Z F t 0) (u : A.Zt F t 0 = B.Zt F t 0) :
    endTerm A F ξ t 0 (-h) p (-q) r + endTerm B F ξ t 0 h p q r = 0 := by
  simp only [endTerm,Panel.transfer,Panel.wave,Panel.pulse,Panel.freq,Panel.factor,v,u,a,b,flux]
  ring

end Green

namespace Gauge.Strip
variable (S : Strip a η C) {F : Frame}

theorem boundary (hx : S.In x) (e : S.P.FollowsLength x) (k : F.Good)
    {p q r : ℝ → ℝ} (d : S.P.Slice x t p q r) (ξ : ℝ)
    (v : (S.P.panel x).Zt F t 1 = 0)
    (u : sin (ξ*(S.P.panel x).Z F t 1) = 0) :
    S.P.changeMoment x F ξ t = S.P.reducedRate x F ξ t -
      Green.endTerm (S.P.panel x) F ξ t 0 (S.P.curvature x t 0) (S.P.slope x t 0)
        (p 0) (q 0) := by
  have j := d.tower_unit S.P (S.length t)
  have m := Green.integrate_field (S.valid hx e) k ξ j
    (d.equation_unit S.P (S.length t)) (S.decay_int hx e k ξ t)
  rw [j.first_end,j.third_end,Green.outer _ _ _ _ _ _ v u,zero_sub,← sub_eq_add_neg] at m
  have a₁ : S.P.unitValue x t 0 = S.P.curvature x t 0 := by
    simp [Wing.unitValue,Weak.flat]
  have b : S.P.unitSlope x t 0 = S.P.slope x t 0 := by
    simp [Wing.unitSlope,Weak.flat]
  rw [a₁,b,show Arc.scale (lengthAt S.l a.w t) p 0 = p 0 by simp [Arc.scale],
    show Arc.scale (lengthAt S.l a.w t) q 0 = q 0 by simp [Arc.scale]] at m
  exact m

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Green.center
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.boundary
