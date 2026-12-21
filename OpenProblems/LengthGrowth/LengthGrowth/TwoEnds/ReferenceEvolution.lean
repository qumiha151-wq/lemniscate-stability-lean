import LengthGrowth.TwoEnds.InitialCurvature

/-! # Curvature evolution in the two moving charts with exact initial readings -/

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

structure Evolution (x : Sources) : Prop extends D.Solution x where
  equation_plus : D.right.P.Evolution x
  equation_minus : D.left.P.Evolution x
  rate_plus : D.right.P.FollowsLength x
  rate_minus : D.left.P.FollowsLength x
  continuous_plus : Continuous (Function.uncurry (D.right.P.curvature x))
  continuous_minus : Continuous (Function.uncurry (D.left.P.curvature x))
  initial : Matched n m l (D.joined x 0)

theorem Solution.evolves (e : D.Solution x) : D.Evolution x :=
  ⟨e,e.right_equation D,e.left_equation D,(e.moves D).1,(e.moves D).2,
    D.right.curvature_cont e.coupled.fixed.1,D.left.curvature_cont e.coupled.fixed.1,
    e.matched D⟩

end System

theorem reference_evolution (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ (D : System a n R (plusEnd n R) (minusEnd n R) η C B) (x : Sources),
          D.Evolution x := by
  obtain ⟨η,C,B,p,j,c,b,q⟩ := equation_seven h
  refine ⟨η,C,B,p,j,c,b,?_⟩
  filter_upwards [q] with R e
  intro n i
  obtain ⟨D,_,_,x,v,_⟩ := e n i
  exact ⟨D,x,v.evolves D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.evolves
#print axioms LengthGrowth.TwoEnds.Motion.reference_evolution
