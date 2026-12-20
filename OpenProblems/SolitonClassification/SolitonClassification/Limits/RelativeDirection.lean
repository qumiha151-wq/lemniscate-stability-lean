import SolitonClassification.Limits.MarkedReturn

/-! # Identify the heading by a unit stress quotient without choosing a lift -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Profile
variable (p : Profile)

variable (g : p.circuit.slow.Chart)

theorem live_mark (g : p.circuit.slow.Chart) (t : ℝ) : 0<p.slow.w t := by
  rw [←p.circuit_w];exact g.live _

include g in
theorem circuit_axis (t : ℝ) : p.slow.e t=p.circuit.slow.e t*p.T p.o := by
  rw [p.slow.argument (p.live_mark g t),p.circuit.slow.argument (g.live t),p.circuit_v,
    p.circuit_frame,mul_assoc]

theorem arc_spin (t : ℝ) :
    spin ((Physical.arc g).ψ t)=p.slow.e t*conj (p.slow.e 0) := by
  have j : p.slow.e t=spin ((Physical.arc g).ψ t)*p.slow.e 0 := by
    rw [p.circuit_axis g t,p.circuit_axis g 0,Physical.direction g t,mul_assoc]
  rw [j,mul_assoc,Complex.mul_conj',p.slow.e_unit (p.live_mark g 0),
    Complex.ofReal_one,one_pow,mul_one]

theorem arc_axis (t : ℝ) :
    spin (2*(Physical.arc g).ψ t)=(p.slow.e t*conj (p.slow.e 0))^2 := by
  rw [two_mul,spin_add,p.arc_spin,sq]

theorem arc_x (t : ℝ) : (Physical.arc g).x t=p.along t/√(p.slow.w t) := by
  simp only [Physical.arc,Exponential.Orbit.X,Exponential.Orbit.sign_true,one_mul,
    Exponential.Orbit.s,p.circuit_along,p.circuit_w]

theorem arc_y (t : ℝ) : (Physical.arc g).y t=p.across t/√(p.slow.w t) := by
  simp only [Physical.arc,Exponential.Orbit.Y,Exponential.Orbit.s,p.circuit_across,p.circuit_w]

theorem arc_speed (t : ℝ) : Exponential.Orbit.speed p.circuit true t=1/√(p.slow.w t) := by
  rw [Exponential.Orbit.speed,Exponential.Orbit.sign_true,Exponential.Orbit.s,p.circuit_w]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.arc_axis
#print axioms ClosedSimilarity.Limits.Profile.arc_x
#print axioms ClosedSimilarity.Limits.Profile.arc_y
#print axioms ClosedSimilarity.Limits.Profile.arc_speed
