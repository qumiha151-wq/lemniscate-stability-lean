import SolitonClassification.Limits.TangentialLaw

/-! # One tangential correction removes the entire first-order phase drift -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def phaseContact (t : ℝ) := p.tangential t/(p.slow.r t*p.slow.w t)
def phaseDefect (a : p.slow.Chart) (t : ℝ) :=
  p.H*(2*p.slow.rate*a.time.symm t-p.H*cumulative p.slow.r t)-p.phaseContact t
def phaseTail (t : ℝ) :=
  3*p.tangential t*p.slow.v t*p.slow.F t/(p.slow.r t^3*p.slow.w t)-
    p.a/(p.slow.r t*p.slow.w t)

theorem phaseContact_period {u : ℝ} (j : p.SupportLap u) :
    Function.Periodic p.phaseContact u := by
  intro x
  rw [phaseContact,phaseContact,p.tg_period j x,Motion.r,Motion.r,p.w_period j x]

theorem phaseDefect_d (a : p.slow.Chart) (t : ℝ) :
    HasDerivAt (p.phaseDefect a) (p.phaseTail t) t := by
  have i := a.live t
  have j := p.slow.r_pos i
  have m := p.slow.rate_pos
  apply (((((a.derivative t).const_mul (2*p.slow.rate)).sub
    ((cumulative_d p.slow.r_c t).const_mul p.H)).const_mul p.H).sub
    ((p.tangential_d t).div ((p.slow.r_d i).mul (p.slow.w_d i)) (mul_ne_zero j.ne' i.ne'))).congr_deriv
  rw [phaseTail,Motion.speed,Motion.clock,p.h_eq,Motion.m]
  simp only [Pi.mul_apply]
  field_simp
  simp only [p.slow.r_sq t]
  ring

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.phaseDefect_d
