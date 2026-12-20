import SolitonClassification.Ray.ShotContinuity

/-! # The exact straight trajectory and its dependence on two parameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport

theorem straight : flight 0 0 = fun s => ![0,0,0,s] := by
  refine (exists_unique_solution 1 (seed 0 0)).unique
    ⟨flight0 0 0,solution_derivative 1 _⟩ ⟨by simp [seed],?_⟩
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [rhs] <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _

def init (c d : ℝ) : Data := (1,seed c d)

theorem init_dist {a c d : ℝ} (k : |c| ≤ a) (f : |d| ≤ a) :
    dist (init c d) (init 0 0) ≤ a := by
  have h := (abs_nonneg c).trans k
  rw [Prod.dist_eq]
  refine max_le (by simpa [init] using h) ((dist_pi_le_iff h).mpr ?_)
  intro i
  fin_cases i <;> simp [init,seed,k,f,h]

theorem flight_estimate {S : ℝ} (p : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, a ≤ 1 → ∀ c d : ℝ, |c| ≤ a → |d| ≤ a →
      ∀ t ∈ Icc 0 S, dist (flight c d t) ![0,0,0,t] ≤ C*a := by
  obtain ⟨C,q,h⟩ := compact_initial_estimate (isCompact_closedBall (init 0 0) 1) p
  refine ⟨C,q,?_⟩
  intro a a1 c d k f t ht
  have l := init_dist k f
  have m := h (init c d) (l.trans a1 : dist _ _ ≤ 1) (init 0 0)
    (Metric.mem_closedBall_self (by norm_num)) t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have n := m.trans (mul_le_mul_of_nonneg_left l q.le)
  rw [Prod.dist_eq] at n
  have r : dist (flight c d t) (flight 0 0 t) ≤ C*a := (le_max_right _ _).trans n
  rw [straight] at r
  exact r

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.straight
#print axioms ClosedSimilarity.Limits.Ray.flight_estimate
