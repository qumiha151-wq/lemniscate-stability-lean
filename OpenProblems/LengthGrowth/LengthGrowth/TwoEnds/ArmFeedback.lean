import LengthGrowth.TwoEnds.ArmFlux

/-! # Exact substitution of the length equation into the coordinate speed -/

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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

def predicted (x : Sources) (t : ℝ) :=
  staticRate a l t - P.variation x t (lengthAt l a.w t)

def transport (x : Sources) (t s : ℝ) :=
  drift (lengthAt l a.w t) a.w (P.move x t) (P.predicted x t) s

def correction (x : Sources) (t : ℝ) := -exp ((η/2)*t) * P.rest x t (lengthAt l a.w t)

theorem predicted_eq (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2) :
    P.predicted x t = -P.full x t (lengthAt l a.w t) - a.w := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have r := hl.trans (length_min hw l t)
  rw [predicted,P.split h hl x ht hb ⟨zero_le_one.trans r,le_rfl⟩,staticRate,speedError]
  ring

theorem predicted_split (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources) (ht : 0 ≤ t) :
    P.predicted x t = fade η t * (weightedRate a l η t + P.correction x t) +
      P.sign * (gamma a (lengthAt l a.w t) (exp (-η*t) • P.path t x)).re := by
  have i : fade η t * exp (η/2*t) = 1 := by
    rw [fade,max_eq_left ht,← exp_add,show -(η/2)*t + η/2*t = 0 by ring,exp_zero]
  rw [predicted,variation,P.first_end h hl _ ht,weightedRate,correction,mul_add,
    ← mul_assoc,i,← mul_assoc,mul_neg,i]
  ring

theorem core_product (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) (t : ℝ) (hs : 0 ≤ s) :
    deriv (truncated a (lengthAt l a.w t)) s * P.rest x t s =
      deriv (truncated a (lengthAt l a.w t)) s * P.pairTerm x t s := by
  rw [rest,mul_add,boundaryTerm,isolated a (hl.trans (length_min hw _ _)) _ _ _ hs,add_zero]

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.predicted_eq
#print axioms LengthGrowth.TwoEnds.Motion.Wing.predicted_split
#print axioms LengthGrowth.TwoEnds.Motion.Wing.core_product
