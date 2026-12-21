import LengthGrowth.TwoEnds.LengthDirections

/-! # A triangular solve for the field, the initial conditions and the two length rates -/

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

variable (U : Constrained a n l m η C (TruncatedLaw a l m))
variable (V : PairGamma a R l m η B)

abbrev Sources := JointInput × Speeds
abbrev Unknowns := PairFields × Speeds

def fieldMap := U.S.comp (ContinuousLinearMap.fst ℝ JointInput Speeds)

def rateMap := ContinuousLinearMap.snd ℝ JointInput Speeds + V.T.comp (fieldMap U)

def solution : Sources →L[ℝ] Unknowns := (fieldMap U).prod (rateMap U V)

theorem solution_apply (x : Sources) :
    solution U V x = (U.S x.1,x.2 + V.T (U.S x.1)) := rfl

theorem field_size (p : 1 ≤ l) (c : 0 ≤ C) (x : Sources) :
    PairBound (fieldMap U x) (C*2*‖x‖) := by
  refine (U.bound x.1.1 x.1.2).enlarge ?_
  rw [mul_assoc C,two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((norm_fst_le x.1).trans (norm_fst_le x))
      ((div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr p)).trans
        ((norm_snd_le x.1).trans (norm_fst_le x)))) c

theorem rate_identity (x : Sources) :
    rateMap U V x - V.T (fieldMap U x) = x.2 := add_sub_cancel_right _ _

theorem rate_size (r : 1 ≤ R) (p : 1 ≤ l) (c : 0 ≤ C) (b : 0 ≤ B) (x : Sources) :
    ‖rateMap U V x‖ ≤ (1+B*(C*2))*sqrt R*‖x‖ := by
  change ‖x.2 + V.T (fieldMap U x)‖ ≤ _
  have j : ‖x.2‖ ≤ sqrt R * ‖x‖ :=
    (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr r))
  refine (norm_add_le _ _).trans ((add_le_add j
    ((V.T.le_of_opNorm_le V.bound _).trans (mul_le_mul_of_nonneg_left
      (field_size U p c x).norm (by positivity)))).trans_eq ?_)
  ring

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.solution_apply
#print axioms LengthGrowth.TwoEnds.Motion.field_size
#print axioms LengthGrowth.TwoEnds.Motion.rate_identity
#print axioms LengthGrowth.TwoEnds.Motion.rate_size
