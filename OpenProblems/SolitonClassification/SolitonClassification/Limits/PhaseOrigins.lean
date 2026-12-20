import SolitonClassification.Limits.PotentialPeriod

/-! # Two phase origins with identical fast samples -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

def SectionAt (p : Profile) (d : ℝ) :=
  ∀ (f : Wave) (s : ℝ), atPhase f (p.slow.rate*(s+d))=atPhase f (p.slow.rate*s)

def atTime (d t : ℝ) := g.time (t+d)
def shiftState (d t : ℝ) := Phased.path p g (t+d)
def clockFactor (d t : ℝ) := p.lapse (atTime g d t)*(p.slow.speed (atTime g d t))⁻¹
def slowData (d : ℝ) := track p.slow.rate p.H⁻¹ (shiftState g d)

theorem section_zero (p : Profile) : p.SectionAt 0 := by
  intro f s;rw [add_zero]

theorem section_tick (p : Profile) : p.SectionAt (tick p.slow.rate) := by
  intro f s
  rw [mul_add,tick,mul_div_cancel₀ _ p.slow.rate_pos.ne',at_p f _]

theorem time_rate (d t : ℝ) :
    HasDerivAt (atTime g d) (p.slow.speed (atTime g d t))⁻¹ t := by
  simpa only [Function.comp_def,mul_one] using!
    (g.time_d (t+d)).comp t ((hasDerivAt_id' t).add_const d)

theorem clockFactor_c (d : ℝ) : Continuous (clockFactor g d) := by
  have i : Continuous (atTime g d) := g.time.continuous.comp (continuous_id'.add_const d)
  have v : Continuous p.lapse := Physical.speed_cont (p.transfer g)
  have k : Continuous p.slow.speed := by
    have a : Continuous p.slow.m := continuous_iff_continuousAt.mpr
      fun t => (p.slow.m_d (g.live t)).continuousAt
    simp_rw [show p.slow.speed=fun t => √(p.slow.w t)-
      1/(2*p.slow.rate)*p.slow.m t*p.slow.F t/p.slow.w t from funext p.slow.speed_eq]
    exact p.slow.w_c.sqrt.sub (((a.const_mul _).mul p.slow.F_c).div p.slow.w_c
      (fun t => (g.live t).ne'))
  exact (v.comp i).mul ((k.comp i).inv₀ fun t => (g.increasing _).ne')

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.section_zero
#print axioms ClosedSimilarity.Limits.Profile.section_tick
#print axioms ClosedSimilarity.Limits.Profile.time_rate
#print axioms ClosedSimilarity.Limits.Profile.clockFactor_c
