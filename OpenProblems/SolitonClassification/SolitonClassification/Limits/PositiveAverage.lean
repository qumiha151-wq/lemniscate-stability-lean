import SolitonClassification.Limits.PowerMeans

/-! # Positivity and the first five physical moments -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem mean_nonneg {f : Wave} (p : ∀ x, 0≤atPhase f x) : 0≤avg f := by
  rw [avg_eq]
  exact div_nonneg (intervalIntegral.integral_nonneg cycle_pos.le (fun t _ => p t)) cycle_pos.le

theorem h_nn : 0≤h := mean_nonneg (f:=r^2) (fun t => sq_nonneg (atPhase r t))

theorem second : avg (u^2)=1/3 := by
  rw [u,←pow_mul,m_four]

theorem third : avg (u^3)=3*γ/5 := by
  rw [recurrence 1,pow_one,mean_u];push_cast;ring

theorem fourth : avg (u^4)=5/21 := by
  rw [recurrence 2,second];norm_num

theorem fifth : avg (u^5)=7*γ/15 := by
  rw [recurrence 3,third];push_cast;ring

theorem variance : γ^2≤1/3 := by
  have z : 0≤avg (u^2-(2*γ) • u+γ^2 • (1:Wave)) := by
    apply mean_nonneg
    intro t
    change 0≤atPhase u t^2-2*γ*atPhase u t+γ^2*1
    nlinarith only [sq_nonneg (atPhase u t-γ)]
  rw [map_add,map_sub,map_smul,map_smul,second,mean_u,mean_one,smul_eq_mul,smul_eq_mul] at z
  linarith only [z]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.h_nn
#print axioms ClosedSimilarity.Limits.Selected.fifth
#print axioms ClosedSimilarity.Limits.Selected.variance
