import LengthGrowth.TwoEnds.RateLipschitz

/-! # A common domain for the two length equations and the curvature equation -/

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

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge

structure System (a : Profile) (n : ℤ) (R l m η C B : ℝ) where
  U : LinearSolve a n R l m η C
  Z : Base a n l m η (B * radius R^2)
  ready : Prepared U
  front : Matching.Front a
  weight : 0 < η
  cost : 1 ≤ C
  long : 2 ≤ R
  small : sizeAt R ≤ 1
  shift : (sqrt η)⁻¹ * (C * sizeAt R) * Join.bound ≤ 1/2
  input : B * radius R^2 ≤ radius R/2

namespace System
variable (D : System a n R l m η C B)

def right : Strip a η C :=
  ⟨R,l,D.U.plus (zero_le_one.trans D.cost) (by linarith [D.long]),D.front,D.weight,D.cost,
    D.long,D.ready.right,D.small,D.shift⟩

def left : Strip a η C :=
  ⟨R,m,D.U.minus (zero_le_one.trans D.cost) (by linarith [D.long]),D.front,D.weight,D.cost,
    D.long,D.ready.left,D.small,D.shift⟩

include D in
theorem lengths : 1 ≤ l ∧ 1 ≤ m := ⟨D.right.initial,D.left.initial⟩

theorem moves (x : Sources) (t : ℝ) :
    D.U.offsets x t = (D.right.P.move x t,D.left.P.move x t) := rfl

theorem realLengths (x : Sources) (t : ℝ) :
    (D.right.len t,D.left.len t) + D.U.offsets x t =
      (D.right.len t + D.right.P.move x t,D.left.len t + D.left.P.move x t) := rfl

end System

theorem systems (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        Nonempty (System a n R (plusEnd n R) (minusEnd n R) η C B) := by
  obtain ⟨η,k,j,q⟩ := equation_seven_linear h (by norm_num : (0:ℝ) < 1/512)
  have b : η < a.w/1024 := by linarith [(lt_min_iff.mp j).2]
  obtain ⟨C,c,v⟩ := prepare h q
  obtain ⟨B,d,g⟩ := base_sources h k b.le
  refine ⟨η,C,B,k,b,c,d,?_⟩
  filter_upwards [eventual_strip η C c,v,g] with R p e z
  intro n i
  obtain ⟨U,u⟩ := e n i
  obtain ⟨Z⟩ := z.2 _ u.right _ u.left n u.turn
  exact ⟨U,Z,u,h,k,c,p.1,p.2.1,p.2.2,z.1⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.moves
#print axioms LengthGrowth.TwoEnds.Motion.systems
