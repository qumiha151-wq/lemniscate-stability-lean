import SolitonClassification.Limits.NoMultiple

/-! # The physical and translated force profiles use the same phase clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Profile
variable (p : Profile)

theorem circuit_rate : p.circuit.slow.rate=p.slow.rate := by
  rw [p.circuit.rate_eq,p.mark,p.rate_eq]

theorem circuit_m : p.circuit.slow.m=p.slow.m := by
  funext s
  rw [Motion.m,Motion.m,Motion.r,Motion.r,p.circuit_w]
  exact congrArg (fun f : ℝ → ℝ => f s/p.slow.r s) p.circuit_k

theorem circuit_speed : p.circuit.slow.speed=p.slow.speed := by
  funext t
  rw [p.circuit.slow.speed_eq,p.slow.speed_eq,p.circuit_w,p.circuit_rate,
    p.circuit_m,p.circuit_f]

def transfer (a : p.slow.Chart) : p.circuit.slow.Chart where
  time := a.time
  live t := by rw [p.circuit_w];exact a.live t
  increasing t := by rw [p.circuit_speed];exact a.increasing t
  derivative t := by rw [p.circuit_speed];exact a.derivative t
  position x := by rw [p.circuit_m,Motion.phaseAt,p.circuit_rate];exact a.position x
  velocity x := by rw [p.circuit_v,Motion.phaseAt,p.circuit_rate];exact a.velocity x

theorem transfer_phase (a : p.slow.Chart) (x : ℝ) :
    (Physical.arc (p.transfer a)).θ (a.time x)=p.slow.rate*x := by
  change Exponential.Orbit.sign true*(p.circuit.slow.rate*a.time.symm (a.time x))=_
  rw [Exponential.Orbit.sign_true,one_mul,p.circuit_rate,a.time.symm_apply_apply]

theorem param (p : Profile) : p.circuit.a=p.a ∧ p.circuit.b=p.b := ⟨rfl,rfl⟩

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.circuit_rate
#print axioms ClosedSimilarity.Limits.Profile.circuit_speed
#print axioms ClosedSimilarity.Limits.Profile.transfer_phase
