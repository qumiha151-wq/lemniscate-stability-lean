import LengthGrowth.TwoEnds.LinearData

/-! # One constant controls the curvature and the square-root-scaled displacements -/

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

def budget (C B : ℝ) := max (C*2) (1+B*(C*2))

theorem budget_pos (c : 0 ≤ C) (b : 0 ≤ B) : 1 ≤ budget C B :=
  le_max_of_le_right (le_add_of_nonneg_right (by positivity))

theorem field_budget (p : 1 ≤ l) (c : 0 ≤ C) (x : Sources) :
    PairBound (fieldMap U x) (budget C B*‖x‖) :=
  (field_size U p c x).enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem rate_budget (r : 1 ≤ R) (p : 1 ≤ l) (c : 0 ≤ C) (b : 0 ≤ B) (x : Sources) :
    ‖rateMap U V x‖ ≤ budget C B * sqrt R * ‖x‖ :=
  (rate_size U V r p c b x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sqrt_nonneg _)) (norm_nonneg _))

theorem solution_norm (r : 1 ≤ R) (p : 1 ≤ l) (c : 0 ≤ C) (b : 0 ≤ B) :
    ‖solution U V‖ ≤ budget C B * sqrt R := by
  have j := zero_le_one.trans (budget_pos c b)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Prod.norm_def]
  exact max_le ((field_budget (B := B) U p c x).norm.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right j (Real.one_le_sqrt.mpr r))
      (norm_nonneg _))) (rate_budget U V r p c b x)

theorem solution_trace (p : 1 ≤ l) (c : 0 ≤ C) (b : 0 ≤ B) :
    ∃ J : ℝ → Sources →L[ℝ] Paths, (∀ t, ‖J t‖ ≤ budget C B) ∧ ∀ x,
      Follows (fieldMap U x).1 (fun t => (J t x).1) ∧
      Follows (fieldMap U x).2 (fun t => (J t x).2) := by
  let F := (ContinuousLinearMap.fst ℝ Fields Fields).comp (fieldMap U)
  let G := (ContinuousLinearMap.snd ℝ Fields Fields).comp (fieldMap U)
  have k := zero_le_one.trans (budget_pos c b)
  obtain ⟨X,e,u⟩ := linear_traces k F (fun x => (field_budget U p c x).1)
  obtain ⟨Y,f,v⟩ := linear_traces k G (fun x => (field_budget U p c x).2)
  refine ⟨fun t => (X t).prod (Y t),?_,fun x => ⟨u x,v x⟩⟩
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ k
  intro x
  rw [Prod.norm_def]
  exact max_le ((X t).le_of_opNorm_le (e t) x) ((Y t).le_of_opNorm_le (f t) x)

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.field_budget
#print axioms LengthGrowth.TwoEnds.Motion.rate_budget
#print axioms LengthGrowth.TwoEnds.Motion.solution_norm
#print axioms LengthGrowth.TwoEnds.Motion.solution_trace
