import SolitonClassification.Gap.StressShift

/-! # Exact moment identities separating angular forcing from the error. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)

def vI (t : ℝ) := s.vw t*s.Y t+s.W t*s.vy t
def vL (t : ℝ) := s.vw t*s.sumSq t+s.W t*(2*s.X t*s.vx t+2*s.Y t*s.vy t)
def ex (t : ℝ) := s.vx t-meanX s.p.a (s.X t) (s.Y t)
def ey (t : ℝ) := s.vy t-meanY s.p.b (s.X t) (s.Y t)
def ew (t : ℝ) := s.vw t+s.W t*(2*s.X t/3)

theorem impulse_d (t : ℝ) : HasDerivAt s.impulse (s.σ t*s.vI t) t := by
  apply ((s.W_d t).mul (s.Y_d t)).congr_deriv
  rw [vI]
  ring

theorem mass_d (t : ℝ) : HasDerivAt s.mass (s.σ t*s.vL t) t := by
  apply ((s.W_d t).mul (((hasDerivAt_const t (3*γ)).add
    ((s.X_d t).pow 2)).add ((s.Y_d t).pow 2))).congr_deriv
  norm_num [vL,sumSq]
  ring

theorem impulse_rate (t : ℝ) :
    s.vI t-s.W t*(s.p.b*γ)=s.ew t*s.Y t+s.W t*s.ey t := by
  rw [vI,ew,ey,meanY]
  ring

theorem mass_rate (t : ℝ) :
    s.vL t=s.ew t*s.sumSq t+s.W t*2*
      ((s.X t*((s.p.a-1)*γ)+s.Y t*(s.p.b*γ))+(s.X t*s.ex t+s.Y t*s.ey t)) := by
  rw [vL,ew,ex,ey,meanX,meanY,sumSq]
  ring

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.impulse_rate
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.mass_rate
