import LengthGrowth.TwoEnds.ArcDynamics

/-! # Opposite orientations and full transmission of physical derivatives -/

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

structure Sections (x : Sources) (t : ℝ) (u v w p q r : ℝ → ℝ) : Prop where
  plus : D.right.P.Slice x t u v w
  minus : D.left.P.Slice x t p q r
  curvature : D.right.P.curvature x t 0 = -D.left.P.curvature x t 0
  slope : D.right.P.slope x t 0 = D.left.P.slope x t 0
  second : u 0 = -p 0
  third : v 0 = q 0

theorem high_traces (h : MatchFour (sectionJet (D.right.P.space x).1 t)
    (sectionJet (D.left.P.space x).1 t)) :
    D.right.P.centerJet x t 2 = -D.left.P.centerJet x t 2 ∧
    D.right.P.centerJet x t 3 = D.left.P.centerJet x t 3 := by
  simp only [Wing.centerJet,h.second,h.third,Complex.neg_re,
    show D.right.P.sign = 1 by rfl,show D.left.P.sign = -1 by rfl]
  constructor <;> ring

theorem Evolution.sections (e : D.Evolution x) :
    ∀ᵐ t ∂half, ∃ u v w p q r, D.Sections x t u v w p q r := by
  have hx := e.coupled.fixed.1
  filter_upwards [D.right.P.slices D.front D.lengths.1 (D.right.move hx) e.equation_plus,
    D.left.P.slices D.front D.lengths.2 (D.left.move hx) e.equation_minus,
    e.curvature.regular.center,half_pos] with t h k b ht
  obtain ⟨u,v,w,j⟩ := h
  obtain ⟨p,q,r,i⟩ := k
  obtain ⟨h₀,h₁⟩ := D.meet x ht.le
  obtain ⟨h₂,h₃⟩ := D.high_traces (x := x) (t := t) b
  exact ⟨u,v,w,p,q,r,j,i,h₀,h₁,by rw [j.second,i.second,h₂],by rw [j.third,i.third,h₃]⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.sections
