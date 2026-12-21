import LengthGrowth.TwoEnds.CurvatureMap

/-! # A fixed point of all three equations on the entire time half-line -/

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

structure Solution (x : Sources) : Prop where
  coupled : D.Coupled D.sources x
  size : ‖x‖ ≤ 2 * (B * radius R^2)
  curvature : Solves a l m η (D.sources x) (D.U.S x).1
  right : Value D.right.len (D.sources x).1 (fun t s => exp (η*t) *
    (staticField a l t s + D.right.P.remainder x t s (D.right.P.jet x t s)))
  left : Value D.left.len (D.sources x).2 (fun t s => -(exp (η*t) *
    (staticField a m t s + D.left.P.remainder x t s (D.left.P.jet x t s))))

theorem unique (g : SmallMap R D.rates) (f : SmallMap R D.sources) :
    ∃! x, D.Solution x := by
  obtain ⟨x,j,v⟩ := D.solve g f
  obtain ⟨p,q⟩ := D.source_values j.fixed.1
  exact ⟨x,⟨j,D.size g f D.sources_zero j,
    j.fixed.law D.U (D.sources_real j.fixed.1),p,q⟩,fun y e => v y e.coupled⟩

theorem Solution.physical (e : D.Solution x) (ht : 0 ≤ t) :
    HasDerivWithinAt (D.span x) (D.endFlux x t) (Ici 0) t ∧
      0 < (D.span x t).1 ∧ 0 < (D.span x t).2 :=
  ⟨e.coupled.equation t ht,e.coupled.positive t⟩

theorem Solution.offsets (e : D.Solution x) (t : ℝ) :
    ‖D.span x t - (lengthAt l a.w t,lengthAt m a.w t)‖ ≤
      (sqrt η)⁻¹ * (C * sizeAt R) :=
  D.span_bound e.coupled.fixed.1 t

end System

theorem equation_seven (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ D : System a n R (plusEnd n R) (minusEnd n R) η C B,
          SmallMap R D.sources ∧ SmallMap R D.rates ∧ ∃! x, D.Solution x := by
  obtain ⟨η,C,B,k,j,c,b,v⟩ := systems h
  refine ⟨η,C,B,k,j,c,b,?_⟩
  filter_upwards [v,System.rates_small h k c,System.sources_small h k c] with R e p q
  intro n i
  obtain ⟨D⟩ := e n i
  exact ⟨D,q D,p D,D.unique (p D) (q D)⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.unique
#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.physical
#print axioms LengthGrowth.TwoEnds.Motion.equation_seven
