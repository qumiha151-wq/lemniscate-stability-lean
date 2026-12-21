import LengthGrowth.TwoEnds.SignedCurvature

/-! # Joining the two signed profiles at a common moving center -/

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

def joined (x : Sources) (t s : ℝ) :=
  if 0 ≤ s then D.right.P.curvature x t s else -D.left.P.curvature x t (-s)

theorem plus_zero (S : Strip a η C) (x : Sources) (t : ℝ) :
    S.P.curvature x t 0 = S.P.sign * exp (-η*t) * (tag (S.P.path t x)).re := by
  erw [Wing.curvature,(mixed_truncated S.front (S.length t)).1,zero_add,S.P.center]

theorem slope_zero (S : Strip a η C) (x : Sources) (t : ℝ) :
    S.P.slope x t 0 = a.p 0 + S.P.sign * exp (-η*t) *
      (rep (S.P.path t x 1) (S.P.path t x 2) 0).re := by
  have p := S.length t
  have f := Chart.origin (w := 0) (r := 0) p (S.P.move x t) (s := 0) (by linarith)
  erw [Wing.slope,Wing.invJ,f.2.1,inv_one,one_mul,(truncation_germ a p).deriv_eq,
    a.k_first,Wing.low,row,observe_eq _ _ le_rfl]
  rfl

theorem meet (x : Sources) (ht : 0 ≤ t) :
    D.right.P.curvature x t 0 = -D.left.P.curvature x t 0 ∧
      D.right.P.slope x t 0 = D.left.P.slope x t 0 := by
  obtain ⟨u,v⟩ := D.U.matched x ht
  have e : tag (D.right.P.path t x) = tag (D.left.P.path t x) := u
  have f : rep (D.right.P.path t x 1) (D.right.P.path t x 2) 0 =
      -rep (D.left.P.path t x 1) (D.left.P.path t x 2) 0 := v
  rw [plus_zero,plus_zero,slope_zero,slope_zero,e,f,Complex.neg_re,
    show D.right.P.sign = 1 by rfl,show D.left.P.sign = -1 by rfl]
  constructor <;> ring

theorem joined_pos (x : Sources) (t : ℝ) (hs : 0 ≤ s) :
    D.joined x t s = D.right.P.curvature x t s := if_pos hs

theorem joined_neg (x : Sources) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    D.joined x t (-s) = -D.left.P.curvature x t s := by
  rcases hs.eq_or_lt with e|e
  · subst s
    rw [neg_zero,D.joined_pos x _ le_rfl,(D.meet x ht).1]
  rw [joined,if_neg (not_le.mpr (neg_neg_of_pos e)),neg_neg]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.meet
#print axioms LengthGrowth.TwoEnds.Motion.System.joined_neg
