import LengthGrowth.TwoEnds.ActualCoordinate

/-! # Uniform closeness in signed arclength on the expanding interval, including the moving center -/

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


variable {z : ℝ}

theorem observed_eq (x : Sources) (t s : ℝ) (i : D.arcIndex x t s ∈ Icc (0:ℝ) 1) :
    D.observed x t s = D.V x t (D.arcIndex x t s) := by
  rw [observed,Neumann.Data.K,Neumann.twin,mul_div_cancel_left₀ _ (two_ne_zero' ℝ),arcFold_eq _ _ i]
  rfl

theorem Evolution.observed_near (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    |D.observed x t s - a.k s| ≤ exp (-η*t)/100 := by
  have i := e.index_mem D hs
  have v := (e.accuracy D b ht i).1
  rw [e.index_eq D] at v
  rwa [D.observed_eq x t s i]

theorem Evolution.observedP_near (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 < t)
    (hs : s ∈ Icc (-48:ℝ) 48) :
    |D.observedP x t s - a.p s| ≤ exp (-η*t)/500 := by
  obtain ⟨u,v⟩ := e.reach D b t
  have i := e.index_mem D (t := t) (s := s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have p := (e.accuracy D b ht.le i).2
  rw [e.index_eq D] at p
  rw [observedP,Neumann.Data.Kjet,Neumann.twin,mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    arcFold_eq _ _ i,(e.fixed_interval D).first _ ht i]
  exact p (abs_le.mpr hs)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.observed_near
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.observedP_near
