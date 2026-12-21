import LengthGrowth.TwoEnds.GridEnds

/-! # Weak time derivative of a cosine coefficient on the moving grid -/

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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

open Grid

def moment (x : Sources) (F : Frame) (ξ : ℝ) :=
  Weak.avg (fun t u => (P.panel x).weight F ξ t u * P.unitValue x t u)

def changeMoment (x : Sources) (F : Frame) (ξ : ℝ) :=
  Weak.avg (fun t u => (P.panel x).variation F ξ t u * P.unitValue x t u +
    (P.panel x).weight F ξ t u * P.unitRate x t u)

end Wing
open Grid
namespace Gauge.Strip
variable (S : Strip a η C)

theorem cosine (hx : S.In x) (e : S.P.FollowsLength x) {F : Frame} (k : F.Good) (ξ : ℝ) :
    Continuous (S.P.moment x F ξ) ∧
    Weak.Identity (S.P.moment x F ξ) (S.P.changeMoment x F ξ) :=
  S.moment_rule hx ((S.valid hx e).cosine _ _ k ξ)

end Gauge.Strip
namespace System
variable (D : System a n R l m η C B)

def cosine (x : Sources) (ξ : ℝ) :=
  D.right.P.moment x (D.frame x) ξ + D.left.P.moment x (D.frame x) ξ

def cosineRate (x : Sources) (ξ : ℝ) :=
  D.right.P.changeMoment x (D.frame x) ξ + D.left.P.changeMoment x (D.frame x) ξ

theorem Evolution.moments (e : D.Evolution x) (ξ : ℝ) :
    Continuous (D.cosine x ξ) ∧ Weak.Identity (D.cosine x ξ) (D.cosineRate x ξ) := by
  obtain ⟨c,r⟩ := D.right.cosine e.coupled.fixed.1 e.rate_plus (e.good D) ξ
  obtain ⟨b,s⟩ := D.left.cosine e.coupled.fixed.1 e.rate_minus (e.good D) ξ
  exact ⟨c.add b,r.sum s⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.moments
