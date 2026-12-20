import SolitonClassification.Limits.CircuitLoads

/-! # Periods of invariant quantities suffice throughout -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius
namespace Circuit
variable (p : Circuit)

structure SupportLap (u : ℝ) : Prop where
  positive : 0<u
  k : Function.Periodic p.K u
  j : Function.Periodic p.J u
  f : Function.Periodic p.slow.F u
  g : Function.Periodic p.tangential u

theorem lap : p.SupportLap p.length := by
  have a (x : ℝ) : p.A*(x+p.length)=p.A*x+p.z.period := by
    rw [length,mul_add,mul_div_cancel₀ _ p.Ap.ne']
  refine ⟨p.length_pos,fun t => ?_,fun t => ?_,fun t => ?_,fun t => ?_⟩
  · rw [K,K,a,p.z.pk]
  · rw [J,J,a,p.z.pv]
  · change p.F (t+p.length)=p.F t
    rw [F,F,a,p.z.pF]
  rw [tangential,tangential,a,p.z.pG]

variable {u : ℝ} (j : p.SupportLap u)
include j

theorem w_period : Function.Periodic p.slow.w u := by
  intro t
  apply (sq_eq_sq₀ (p.slow.w_nn _) (p.slow.w_nn _)).mp
  rw [p.slow.w_sq,p.slow.w_sq]
  change (p.K (t+u)^2/2)^2+p.J (t+u)^2=_
  rw [j.k,j.j];rfl

theorem m_period : Function.Periodic p.slow.m u := by
  intro t
  rw [Motion.m,Motion.m,Motion.r,Motion.r,p.w_period j t]
  exact congrArg (fun x => x/√(2*p.slow.w t)) (j.k t)

theorem v_period : Function.Periodic p.slow.v u := by
  intro t
  rw [Motion.v,Motion.v,p.w_period j t]
  exact congrArg (fun x => x/p.slow.w t) (j.j t)

theorem speed_period : Function.Periodic p.slow.speed u := by
  intro t
  rw [p.slow.speed_eq,p.slow.speed_eq,p.w_period j t,p.m_period j t,j.f t]

theorem along_period : Function.Periodic p.along u := by
  intro t
  simp only [along,Motion.cosine,p.m_period j t,j.g t,p.v_period j t,j.f t]

theorem across_period : Function.Periodic p.across u := by
  intro t
  simp only [across,Motion.cosine,p.m_period j t,j.g t,p.v_period j t,j.f t]

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.lap
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.w_period
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.along_period
