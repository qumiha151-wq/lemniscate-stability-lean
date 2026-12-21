import LengthGrowth.TwoEnds.GluedFields

/-! # Reading a global field in the two reference coordinates -/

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

variable {f g : ℝ → ℝ → ℝ} {z : ℝ}

def Reads (x : Sources) (t : ℝ) (v f g : ℝ → ℝ) : Prop :=
  ∀ s, 0 ≤ s → v ((D.right.P.panel x).Z (D.frame x) t s) = f s ∧
    v ((D.left.P.panel x).Z (D.frame x) t s) = g s

theorem Evolution.coordinates (e : D.Evolution x) (t s : ℝ) :
    D.point x t ((D.right.P.panel x).Z (D.frame x) t s) = (D.right.P.panel x).X t s ∧
    D.point x t ((D.left.P.panel x).Z (D.frame x) t s) = -(D.left.P.panel x).X t s := by
  have k := ((e.good D).positive t).ne'
  simp only [point,Panel.Z,mul_div_cancel₀ _ k,add_sub_cancel_left,
    show (D.right.P.panel x).sign = 1 by rfl,show (D.left.P.panel x).sign = -1 by rfl,
    one_mul,neg_one_mul,and_self]

theorem Evolution.read (e : D.Evolution x) (ht : 0 ≤ t) (j : f t 0 = g t 0) :
    D.Reads x t (D.glue x f g t) (f t) (g t) := by
  obtain ⟨p,q⟩ := e.charts D
  intro s hs
  obtain ⟨u,v⟩ := e.coordinates D t s
  have r := p.mono _ t |>.monotone hs
  rw [(D.right.P.panel_ends x t).1] at r
  have a : D.glue x f g t ((D.right.P.panel x).Z (D.frame x) t s) = f t s := by
    rw [glue,max_eq_left ht,pull,u,if_pos r,p.back]
  refine ⟨a,?_⟩
  rcases hs.eq_or_lt with rfl|k
  · rw [(D.center_grid x t).2.1,← (D.center_grid x t).1,a,j]
  have b := q.mono _ t k
  rw [(D.left.P.panel_ends x t).1] at b
  rw [glue,max_eq_left ht,pull,v,if_neg (not_le.mpr (neg_neg_of_pos b)),neg_neg,q.back]

theorem Evolution.cover (e : D.Evolution x) (t : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ s ∈ Icc (0:ℝ) 1, (D.right.P.panel x).Z (D.frame x) t s = z ∨
      (D.left.P.panel x).Z (D.frame x) t s = z := by
  have c (P : Panel) : Continuous (P.Z (D.frame x) t) :=
    continuous_iff_continuousAt.mpr fun s => (P.z_space _ _ s).continuousAt
  obtain ⟨f,g,_⟩ := D.center_grid x t
  obtain ⟨u,v,_⟩ := e.outer D t
  rcases le_total (D.alpha x t) z with h|h
  · obtain ⟨s,w,r⟩ := intermediate_value_Icc zero_le_one
      (c (D.right.P.panel x)).continuousOn (show z ∈ _ from ⟨f.trans_le h,hz.2.trans_eq u.symm⟩)
    exact ⟨s,w,.inl r⟩
  obtain ⟨s,w,r⟩ := intermediate_value_Icc' zero_le_one
    (c (D.left.P.panel x)).continuousOn (show z ∈ _ from ⟨v.trans_le hz.1,h.trans_eq g.symm⟩)
  exact ⟨s,w,.inr r⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.read
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.cover
