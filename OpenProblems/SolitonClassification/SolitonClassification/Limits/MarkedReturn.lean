import SolitonClassification.Limits.MarkedCircuit

/-! # Rebasing preserves each given support period and its lifted rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Profile
variable (p : Profile)

theorem circuit_lap {u : ℝ} (i : p.SupportLap u) : p.circuit.SupportLap u := by
  refine ⟨i.positive,?_,?_,?_,?_⟩
  · rw [p.circuit_k]
    intro s
    change p.c.k (p.arcAt (s+u))/p.A=p.c.k (p.arcAt s)/p.A
    rw [p.arc_shift,i.k _]
  · rw [p.circuit_j]
    intro s
    change p.c.v (p.arcAt (s+u))/p.A^2=p.c.v (p.arcAt s)/p.A^2
    rw [p.arc_shift,i.v _]
  · rw [p.circuit_f];exact p.force_period i
  rw [p.circuit_g];exact p.tg_period i

theorem circuit_angle (t : ℝ) : Physical.turn p.circuit t=
    ∫ x in p.o..p.arcAt t, p.c.k x := by
  rw [Physical.turn,cumulative,p.scale]
  change (∫ x in (0:ℝ)..p.A*t, p.c.k (p.o+x))=_
  rw [intervalIntegral.integral_comp_add_left,add_zero];rfl

theorem circuit_turn {u : ℝ} (i : p.SupportLap u) :
    Physical.turn p.circuit u=p.totalTurn u := by
  rw [p.circuit_angle,arcAt,i.k.intervalIntegral_add_eq p.o 0,zero_add];rfl

theorem circuit_frame (t : ℝ) : p.slow.T t=p.circuit.slow.T t*p.T p.o := by
  have e : p.circuit.slow.T t=spin (Physical.turn p.circuit t) := by
    rw [Physical.turn_eq];rfl
  rw [e]
  change p.T (p.arcAt t)=spin (Physical.turn p.circuit t)*p.T p.o
  rw [p.circuit_angle]
  exact p.c.lowBendingCurve.tangent_eq_exp_integral_curvature _ _

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.circuit_lap
#print axioms ClosedSimilarity.Limits.Profile.circuit_turn
#print axioms ClosedSimilarity.Limits.Profile.circuit_frame
