import LengthGrowth.TwoEnds.RateSolution

/-! # Uniform product estimates on the field solution and its continuous low derivatives -/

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

namespace LinearSolve
variable (H₁ : LinearSolve a n R l m η C)

theorem solves (r : RealPair x.1.1) : Solves a l m η x.1.1 (H₁.S x).1 :=
  ⟨H₁.domain x,(H₁.law x).1.equality (H₁.domain x).right r.right,
    (H₁.law x).2.equality (H₁.domain x).left r.left⟩

theorem matched (x : Sources) (ht : 0 ≤ t) :
    MatchLow (H₁.J t x).1 (H₁.J t x).2 :=
  (H₁.domain x).center.every (H₁.right x) (H₁.left x) ht

theorem path (x : Sources) : Continuous (fun t => H₁.J t x) :=
  (H₁.right x).1.prodMk (H₁.left x).1

theorem trace_bound (x : Sources) (t : ℝ) : ‖H₁.J t x‖ ≤ C * ‖x‖ :=
  (H₁.J t).le_of_opNorm_le (H₁.trace t) x

theorem trace_close (x y : Sources) (t : ℝ) :
    ‖H₁.J t x - H₁.J t y‖ ≤ C * ‖x-y‖ := by
  rw [← map_sub]
  exact H₁.trace_bound _ _

theorem field_close (x y : Sources) :
    PairBound ((H₁.S x).1 - (H₁.S y).1) (C * ‖x-y‖) := by
  rw [← Prod.fst_sub,← map_sub]
  exact H₁.field (x-y)

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.solves
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.matched
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.trace_close
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.field_close
