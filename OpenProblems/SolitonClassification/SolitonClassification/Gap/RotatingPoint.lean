import SolitonClassification.Gap.ComplexPair

/-! # Complex equation for the moving support coordinate -/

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


def point (t : ℝ) := coord (s.A.x t) (s.A.y t)
def phase (t : ℝ) := spin (2*s.A.ψ t)
def beam (t : ℝ) := coord (read s.A u t) (-read s.A vW t)
def sourceX := wx s.A s.p.a s.p.b
def sourceY := wy s.A s.p.a s.p.b
def baseRate (t : ℝ) : ℂ := (s.A.sample Selected.W t:ℂ)/2-(s.A.sample B₂ t:ℂ)/2*Complex.I

theorem rotate_source (t : ℝ) :
    coord (s.sourceX t) (s.sourceY t)=(s.p.D-1)*s.beam t := by
  unfold sourceX sourceY wx wy beam Exponential.Circuit.D
  apply Complex.ext <;> simp [coord] 
  ring

theorem velocity (t : ℝ) :
    coord (s.A.sample X₁ t+s.sourceX t) (s.A.sample X₂ t+s.sourceY t)=
      s.p.D*s.beam t+s.point t*s.baseRate t := by
  rw [coord_add,s.rotate_source]
  simp only [point,beam,baseRate,Arc.sample,X₁,X₂,B₂,at_add,at_sub,at_neg,at_scale,read]
  apply Complex.ext <;> simp [coord] <;> ring

theorem point_d (t : ℝ) :
    HasDerivAt s.point ((s.σ t:ℂ)*(s.p.D*s.beam t+s.point t*s.baseRate t)) t := by
  rw [←s.velocity]
  exact coord_d (s.orbit t).dx (s.orbit t).dy

theorem phase_d (t : ℝ) :
    HasDerivAt s.phase ((s.σ t:ℂ)*s.A.sample B₂ t*Complex.I*s.phase t) t :=
  s.A.spin_d (s.orbit t)

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.point_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.phase_d
