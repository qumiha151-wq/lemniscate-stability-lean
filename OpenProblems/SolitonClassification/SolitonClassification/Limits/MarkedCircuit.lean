import SolitonClassification.Limits.ShiftForces

/-! # Identifying all scalar slow data at the marked stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Profile
variable (p : Profile)

theorem circuit_w : p.circuit.slow.w=p.slow.w := by
  funext s
  rw [p.circuit.scaled_size,p.slow_size,p.scale,p.mark,p.A_sq]
  rfl

theorem circuit_min : p.circuit.minimumStress=p.minimumStress := by
  rw [Exponential.Circuit.minimumStress,p.circuit_w];rfl

theorem circuit_k : p.circuit.K=p.slow.K := by
  funext s;rw [Exponential.Circuit.K,p.scale];rfl

theorem circuit_j : p.circuit.J=p.slow.J := by
  funext s;rw [Exponential.Circuit.J,p.scale];rfl

theorem circuit_f : p.circuit.slow.F=p.slow.F := by
  funext s
  change p.circuit.F s=p.c.force (p.arcAt s)/p.A
  rw [Exponential.Circuit.F,p.scale,←p.orbit_force];rfl

theorem circuit_g : p.circuit.tangential=p.tangential := by
  funext s;rw [Exponential.Circuit.tangential,p.scale];rfl

theorem circuit_v : p.circuit.slow.v=p.slow.v := by
  funext s
  rw [Motion.v,Motion.v,p.circuit_w]
  exact congrArg (fun f : ℝ → ℝ => f s/p.slow.w s) p.circuit_j

theorem circuit_cos : p.circuit.slow.cosine=p.slow.cosine := by
  funext s
  rw [Motion.cosine,Motion.cosine,Motion.m,Motion.m,Motion.r,Motion.r,p.circuit_w]
  exact congrArg (fun f : ℝ → ℝ => (f s/p.slow.r s)^2) p.circuit_k

theorem circuit_along : p.circuit.along=p.along := by
  funext s
  rw [Exponential.Circuit.along,p.circuit_cos,p.circuit_g,p.circuit_v,p.circuit_f];rfl

theorem circuit_across : p.circuit.across=p.across := by
  funext s
  rw [Exponential.Circuit.across,p.circuit_cos,p.circuit_g,p.circuit_v,p.circuit_f];rfl

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.circuit_min
#print axioms ClosedSimilarity.Limits.Profile.circuit_along
#print axioms ClosedSimilarity.Limits.Profile.circuit_across
