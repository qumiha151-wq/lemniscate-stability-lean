import LengthGrowth.TwoEnds.WholeFrame

/-! # Stationary outer ends and a single velocity at the center -/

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

open Grid

def alpha (x : Sources) (t : ℝ) := (D.frame x).offset t / (D.frame x).width t

theorem Evolution.middle (e : D.Evolution x) (t : ℝ) : D.alpha x t ∈ Ioo (0:ℝ) 1 := by
  have p := e.coupled.positive t
  rw [alpha,(D.frame_span x t).1,(D.frame_span x t).2]
  exact ⟨div_pos p.2 (add_pos p.1 p.2),(div_lt_one (add_pos p.1 p.2)).mpr
    (lt_add_of_pos_left _ p.1)⟩

theorem center_grid (x : Sources) (t : ℝ) :
    (D.right.P.panel x).Z (D.frame x) t 0 = D.alpha x t ∧
    (D.left.P.panel x).Z (D.frame x) t 0 = D.alpha x t ∧
    (D.right.P.panel x).Zt (D.frame x) t 0 = (D.left.P.panel x).Zt (D.frame x) t 0 := by
  have p := D.right.P.panel_ends x t
  have q := D.left.P.panel_ends x t
  simp only [Panel.Zt,Panel.Z,p.1,q.1,p.2.2.1,q.2.2.1,mul_zero,add_zero,alpha,and_self]

theorem Evolution.outer (e : D.Evolution x) (t : ℝ) :
    (D.right.P.panel x).Z (D.frame x) t 1 = 1 ∧
    (D.left.P.panel x).Z (D.frame x) t 1 = 0 ∧
    (D.right.P.panel x).Zt (D.frame x) t 1 = 0 ∧
    (D.left.P.panel x).Zt (D.frame x) t 1 = 0 := by
  have p := D.right.P.panel_ends x t
  have q := D.left.P.panel_ends x t
  have h : (D.right.P.panel x).sign = 1 := rfl
  have b : (D.left.P.panel x).sign = -1 := rfl
  have u : (D.right.P.panel x).Z (D.frame x) t 1 = 1 := by
    rw [Panel.Z,h,p.2.1,one_mul,add_comm]
    exact div_self (e.good D |>.positive t).ne'
  have v : (D.left.P.panel x).Z (D.frame x) t 1 = 0 := by
    rw [Panel.Z,b,q.2.1,neg_one_mul,show (D.frame x).offset t = D.left.P.armLength x t from rfl,
      add_neg_cancel,zero_div]
  refine ⟨u,v,?_,?_⟩
  · rw [Panel.Zt,u,h,p.2.2.2,one_mul,one_mul,add_comm,
      show (D.frame x).total t = D.right.P.armSpeed x t + D.left.P.armSpeed x t from rfl,
      show (D.frame x).left t = D.left.P.armSpeed x t from rfl,sub_self,zero_div]
  rw [Panel.Zt,v,b,q.2.2.2,neg_one_mul,zero_mul,
    show (D.frame x).left t = D.left.P.armSpeed x t from rfl,add_neg_cancel,sub_zero,zero_div]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.outer
#print axioms LengthGrowth.TwoEnds.Motion.System.center_grid
