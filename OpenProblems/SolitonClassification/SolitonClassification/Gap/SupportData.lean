import SolitonClassification.Gap.LiveSupport

/-! # A periodic system with common positive time change and explicit residuals. -/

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

def X := xBar s.A s.p.a s.p.b s.ε
def Y := yBar s.A s.p.a s.p.b s.ε
def W := wBar s.A s.ε
def Ψ := ψBar s.A s.ε

def vx (t : ℝ) := meanX s.p.a (s.A.x t) (s.A.y t)+s.ε/s.A.w t*remX s.A s.p.a s.p.b t
def vy (t : ℝ) := meanY s.p.b (s.A.x t) (s.A.y t)+s.ε/s.A.w t*remY s.A s.p.a s.p.b t
def vw (t : ℝ) := -s.A.w t*(2*s.A.x t/3)+s.ε*remW s.A s.p.a s.p.b t
def vψ (t : ℝ) := -s.A.y t/3+s.ε/s.A.w t*remΨ s.A s.p.a s.p.b t

theorem X_d (t : ℝ) : HasDerivAt s.X (s.σ t*s.vx t) t := xBar_d _ (s.orbit t)
theorem Y_d (t : ℝ) : HasDerivAt s.Y (s.σ t*s.vy t) t := yBar_d _ (s.orbit t)
theorem W_d (t : ℝ) : HasDerivAt s.W (s.σ t*s.vw t) t := wBar_d _ (s.orbit t)
theorem Ψ_d (t : ℝ) : HasDerivAt s.Ψ (s.σ t*s.vψ t) t := ψBar_d _ (s.orbit t)

theorem X_period : Function.Periodic s.X s.l := (s.shift.corrected _ _ _).1
theorem Y_period : Function.Periodic s.Y s.l := (s.shift.corrected _ _ _).2.1
theorem W_period : Function.Periodic s.W s.l := (s.shift.corrected s.p.a s.p.b _).2.2.1
theorem Ψ_inc : s.Ψ s.l-s.Ψ 0=s.α := (s.shift.corrected s.p.a s.p.b _).2.2.2

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.X_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.Ψ_inc
