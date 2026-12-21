import LengthGrowth.TwoEnds.ArmIntegral

/-! # Transport of an anchored primitive to the fixed interval -/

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

variable {p q f g : ℝ → ℝ}

theorem Evolution.join_integral (e : D.Evolution x) (c : Continuous v)
    (j : D.Reads x t u f (-g)) (h : D.Reads x t v p q)
    (r : Integrated ((D.right.P.panel x).J t) f p)
    (b : Integrated ((D.left.P.panel x).J t) g q)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    u z - u (D.alpha x t) =
      ∫ y in D.alpha x t..z, (D.frame x).width t * v y := by
  obtain ⟨s,hs,m⟩ := e.cover D t hz
  have k := e.good D
  have n := (k.positive t).ne'
  obtain ⟨l,w,_⟩ := D.center_grid x t
  rcases m with rfl|rfl
  · rw [← l,(j s hs.1).1,(j 0 le_rfl).1,r s hs,
      Panel.substitution (v := fun s => (D.frame x).width t * v s) _ _ (e.charts D).1 k (continuous_const.mul c)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro a ha
    dsimp only
    rw [(h a ha.1).1,Panel.Zu,show (D.right.P.panel x).sign = 1 from rfl,one_mul]
    field_simp
  rw [← w,(j s hs.1).2,(j 0 le_rfl).2,Pi.neg_apply,Pi.neg_apply,
    show -g s - -g 0 = -(g s - g 0) by ring,b s hs,← intervalIntegral.integral_neg,
    Panel.substitution (v := fun s => (D.frame x).width t * v s) _ _ (e.charts D).2 k (continuous_const.mul c)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  intro a ha
  dsimp only
  rw [(h a ha.1).2,Panel.Zu,show (D.left.P.panel x).sign = -1 from rfl,neg_one_mul]
  field_simp

theorem Evolution.left_integral (e : D.Evolution x) (c : Continuous v)
    (j : D.Reads x t u f (-g)) (h : D.Reads x t v p q)
    (r : Integrated ((D.right.P.panel x).J t) f p)
    (b : Integrated ((D.left.P.panel x).J t) g q)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    u z - u 0 = ∫ y in (0:ℝ)..z, (D.frame x).width t * v y := by
  have d := e.join_integral D c j h r b hz
  have k := e.join_integral D c j h r b (left_mem_Icc.mpr zero_le_one)
  have m : Continuous (fun s => (D.frame x).width t * v s) := (continuous_const (y := (D.frame x).width t)).mul c
  rw [intervalIntegral.integral_symm] at k
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (m.intervalIntegrable 0 (D.alpha x t)) (m.intervalIntegrable _ z)]
  linarith

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.left_integral
