import SolitonClassification.Limits.SignChanges
import SolitonClassification.Limits.AbsoluteRate
import SolitonClassification.Limits.FullEnergy

/-! # Energy, total absolute curvature and the stress moments in physical variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def arcBending (s t : ℝ) := (∫ x in p.arcAt s..p.arcAt t,p.c.k x^2)/2
def arcTurning (s t : ℝ) := ∫ x in p.arcAt s..p.arcAt t,|p.c.k x|
def arcFrequency (s t : ℝ) := (∫ x in s..t,p.slow.r x)/cycle
def arcStress (s t : ℝ) := ∫ x in s..t,p.slow.w x

theorem frequency_eq (s t : ℝ) : p.arcFrequency s t =
    √2/cycle*(∫ x in s..t,√(p.slow.w x)) := by
  have e (x : ℝ) : p.slow.r x=√2*√(p.slow.w x) :=
    Real.sqrt_mul (by norm_num) _
  rw [arcFrequency]
  simp_rw [e,intervalIntegral.integral_const_mul]
  ring

theorem arc_bending_eq (s t : ℝ) :
    (∫ x in s..t,p.slow.density x) = p.arcBending s t/p.A^3 := by
  have h (x : ℝ) : p.slow.density x=p.c.k (p.A*x+p.o)^2/p.A^2/2 := by
    simp only [Motion.density,slow,arcAt,add_comm p.o,div_pow]
  simp_rw [h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_add (fun x => p.c.k x^2) p.Ap.ne' p.o,
    arcBending,arcAt,arcAt,add_comm p.o,add_comm p.o,smul_eq_mul]
  ring

theorem arc_turning_eq (s t : ℝ) :
    (∫ x in s..t,|p.slow.K x|) = p.arcTurning s t/p.H := by
  have h (x : ℝ) : |p.slow.K x|=|p.c.k (p.A*x+p.o)|/p.A := by
    change |p.c.k (p.arcAt x)/p.A|=_
    rw [arcAt,add_comm p.o,abs_div,abs_of_pos p.Ap]
  simp_rw [h]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_add (fun x => |p.c.k x|) p.Ap.ne' p.o,
    arcTurning,arcAt,arcAt,add_comm p.o,add_comm p.o,smul_eq_mul,←p.A_sq]
  ring

theorem arc_period_energy (s : ℝ) : p.arcBending s (s+p.length)/p.A^3=p.energy := by
  rw [←p.arc_bending_eq,p.integral s |>.symm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => p.slow.primitive_d t) (p.slow.density_c.intervalIntegrable _ _)]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.frequency_eq
#print axioms ClosedSimilarity.Limits.Profile.arc_bending_eq
#print axioms ClosedSimilarity.Limits.Profile.arc_turning_eq
#print axioms ClosedSimilarity.Limits.Profile.arc_period_energy
