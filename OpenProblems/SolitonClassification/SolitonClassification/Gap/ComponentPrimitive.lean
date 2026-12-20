import SolitonClassification.Gap.DrivenArc

/-! # The two Riccati components with arbitrary rotation and dilation. -/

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

def alongP (p : Arc) (a b t : ℝ) :=
  a*read p r t+b*read p U t-p.y t*bearingP p t+p.x t/2*radialP p t

def normalP (p : Arc) (a b t : ℝ) :=
  -a*read p U t+b*read p r t+p.x t*bearingP p t+p.y t/2*radialP p t

def alongD (p : Arc) (a b t : ℝ) :=
  -(dy p a b t*bearingP p t+p.y t*bearingD p a b t)+
    (dx p a b t/2*radialP p t+p.x t/2*radialD p a b t)

def normalD (p : Arc) (a b t : ℝ) :=
  (dx p a b t*bearingP p t+p.x t*bearingD p a b t)+
    (dy p a b t/2*radialP p t+p.y t/2*radialD p a b t)

def meanX (a x y : ℝ) := a*γ+(x^2-y^2)/3
def meanY (b x y : ℝ) := b*γ+2*x*y/3

variable (p : Arc) {a b ε m t : ℝ} (h : run p a b ε m t)
include h

theorem along_d : HasDerivAt (alongP p a b)
    (m*(alongD p a b t+p.phaseSpeed ε t*(dx p a b t-meanX a (p.x t) (p.y t)))) t := by
  apply (((((p.from_phase h r_d).const_mul a).add ((p.from_phase h U_d).const_mul b)).sub
    (h.dy.mul (bearing_d p h))).add ((h.dx.div_const 2).mul (radial_d p h))).congr_deriv
  simp only [alongD,dx,dy,wx,read,meanX,Arc.sample,X₁,at_add,at_scale,at_sub,at_1]
  ring

theorem normal_d : HasDerivAt (normalP p a b)
    (m*(normalD p a b t+p.phaseSpeed ε t*(dy p a b t-meanY b (p.x t) (p.y t)))) t := by
  apply (((((p.from_phase h U_d).const_mul (-a)).add ((p.from_phase h r_d).const_mul b)).add
    (h.dx.mul (bearing_d p h))).add ((h.dy.div_const 2).mul (radial_d p h))).congr_deriv
  simp only [normalD,dx,dy,wy,read,meanY,Arc.sample,X₂,at_add,at_scale,at_sub,at_neg,at_1]
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.along_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.normal_d
