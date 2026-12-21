import LengthGrowth.TwoEnds.LinearOutputs

/-! # Right inverse of all three linear equations in the fixed-center coordinates -/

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

structure LinearSolve (a : Profile) (n : ℤ) (R l m η C : ℝ) where
  S : Sources →L[ℝ] Unknowns
  J : ℝ → Sources →L[ℝ] Paths
  size : ‖S‖ ≤ C * sqrt R
  field : ∀ x, PairBound (S x).1 (C * ‖x‖)
  trace : ∀ t, ‖J t‖ ≤ C
  right : ∀ x, Follows (S x).1.1 (fun t => (J t x).1)
  left : ∀ x, Follows (S x).1.2 (fun t => (J t x).2)
  domain : ∀ x, Paired l m a.w η (S x).1
  law : ∀ x, TruncatedLaw a l m x.1.1 (S x).1
  initial : ∀ x, fderiv ℝ (constraints a n m l) 0 (starts (J 0 x)) = x.1.2
  lengths : ∀ x, traceSpeed (S x).2 =ᵐ[half] fun t =>
    traceSpeed x.2 t + loadRates a l m η t (J t x)

include U V in
theorem linear_solve (r : 1 ≤ R) (p : 1 ≤ l) (c : 0 ≤ C) (b : 0 ≤ B) :
    Nonempty (LinearSolve a n R l m η (budget C B)) := by
  obtain ⟨J,h,y⟩ := solution_trace U p c b
  refine ⟨solution U V,J,solution_norm U V r p c b,field_budget U p c,h,
    fun x => (y x).1,fun x => (y x).2,fun x => U.regular x.1,fun x => U.law x.1.1 x.1.2,
    fun x => U.target x.1.1 x.1.2 _ _ (y x).1 (y x).2,?_⟩
  intro x
  filter_upwards [trace_add x.2 (V.T (fieldMap U x)),(V.path (y x).1 (y x).2).2] with t i j
  change traceSpeed (x.2 + V.T (fieldMap U x)) t = _
  rw [i,Pi.add_apply,j]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.linear_solve
