import SolitonClassification.Limits.Accumulated
import SolitonClassification.Limits.ShortestProfiles

/-! # The normalized energy of a physical closed period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def bending := (∫ s in (0:ℝ)..p.c.period, p.c.k s^2)/2
def energy := p.bending/p.A^3

theorem integral (a : ℝ) : p.slow.primitive (a+p.length)-p.slow.primitive a=p.energy := by
  have m : Function.Periodic (fun s => p.c.k s^2) p.c.period := by
    intro s;simp only [p.c.periodic_k s]
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => p.slow.primitive_d t) (p.slow.density_c.intervalIntegrable _ _)]
  have h (t : ℝ) : p.slow.density t=p.c.k (p.A*t+p.o)^2/p.A^2/2 := by
    simp only [Motion.density,slow,arcAt,add_comm p.o,div_pow]
  simp_rw [h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_add (fun s => p.c.k s^2) p.Ap.ne' p.o,
    mul_add,mul_comm p.A p.length,length,div_mul_cancel₀ _ p.Ap.ne',
    show p.A*a+p.c.period+p.o=p.A*a+p.o+p.c.period by ring,
    m.intervalIntegral_add_eq _ 0,zero_add,smul_eq_mul,energy,bending]
  ring

theorem primitive_le {a b : ℝ} (h : b-a≤p.length) :
    p.slow.primitive b-p.slow.primitive a≤p.energy := by
  rw [←p.integral a]
  exact sub_le_sub (p.slow.monotone (show b≤a+p.length by linarith)) le_rfl

theorem energy_nn : 0≤p.energy := by
  rw [←p.integral 0,zero_add,sub_nonneg]
  exact p.slow.monotone p.length_pos.le

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.integral
#print axioms ClosedSimilarity.Limits.Profile.primitive_le
