import LengthGrowth.TwoEnds.RowDerivative

/-! # Two oriented arms with a common positive base profile -/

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


structure Wing (l w η C : ℝ) where
  sign : ℝ
  unit : |sign| = 1
  space : Sources →L[ℝ] Fields
  path : ℝ → Sources →L[ℝ] LowJet
  rate : Sources →L[ℝ] Speed
  domain : ∀ x, ArmRegular l w η (space x)
  follows : ∀ x, Follows (space x) (fun t => path t x)
  space_le : ∀ x, ‖space x‖ ≤ C * ‖x‖
  path_le : ∀ x t, ‖path t x‖ ≤ C * ‖x‖
  rate_le : ∀ x, ‖rate x‖ ≤ C * ‖x‖

namespace LinearSolve
variable (U : LinearSolve a n R l m η C)

theorem enlarge_sqrt (c : 0 ≤ C) (r : 1 ≤ R) (x : Sources) :
    C * ‖x‖ ≤ C * sqrt R * ‖x‖ :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right c (one_le_sqrt.mpr r)) (norm_nonneg _)

def plus (c : 0 ≤ C) (r : 1 ≤ R) : Wing l a.w η (C*sqrt R) where
  sign := 1
  unit := abs_one
  space := (ContinuousLinearMap.fst ℝ Fields Fields).comp
    ((ContinuousLinearMap.fst ℝ PairFields Speeds).comp U.S)
  path t := (ContinuousLinearMap.fst ℝ LowJet LowJet).comp (U.J t)
  rate := (ContinuousLinearMap.fst ℝ Speed Speed).comp
    ((ContinuousLinearMap.snd ℝ PairFields Speeds).comp U.S)
  domain x := (U.domain x).right
  follows x := U.right x
  space_le x := (U.field x).1.norm.trans (enlarge_sqrt c r x)
  path_le x t := (norm_fst_le (U.J t x)).trans ((U.trace_bound x t).trans (enlarge_sqrt c r x))
  rate_le x := (norm_fst_le (U.S x).2).trans (U.rate_bound x)

def minus (c : 0 ≤ C) (r : 1 ≤ R) : Wing m a.w η (C*sqrt R) where
  sign := -1
  unit := by simp
  space := (ContinuousLinearMap.snd ℝ Fields Fields).comp
    ((ContinuousLinearMap.fst ℝ PairFields Speeds).comp U.S)
  path t := (ContinuousLinearMap.snd ℝ LowJet LowJet).comp (U.J t)
  rate := (ContinuousLinearMap.snd ℝ Speed Speed).comp
    ((ContinuousLinearMap.snd ℝ PairFields Speeds).comp U.S)
  domain x := (U.domain x).left
  follows x := U.left x
  space_le x := (U.field x).2.norm.trans (enlarge_sqrt c r x)
  path_le x t := (norm_snd_le (U.J t x)).trans ((U.trace_bound x t).trans (enlarge_sqrt c r x))
  rate_le x := (norm_snd_le (U.S x).2).trans (U.rate_bound x)

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.plus
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.minus
