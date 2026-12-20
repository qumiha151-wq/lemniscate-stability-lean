import SolitonClassification.Gap.VariableFloor

/-! # Keep the rotation terms inside the first-order averaging step. -/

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

variable (p : Arc) (a b : ℝ)

def read (p : Arc) (f : Wave) (t : ℝ) := atPhase f (p.θ t)
def wx (p : Arc) (a b t : ℝ) := (a-1)*read p u t+b*read p vW t
def wy (p : Arc) (a b t : ℝ) := -(a-1)*read p vW t+b*read p u t

def dx (p : Arc) (a b t : ℝ) := p.sample X₁ t+wx p a b t
def dy (p : Arc) (a b t : ℝ) := p.sample X₂ t+wy p a b t

def run (p : Arc) (a b ε m t : ℝ) := p.Follows ε t m (wx p a b t) (wy p a b t)

theorem actual {z : Circuit} (g : z.slow.Chart) (t : ℝ) :
    run (Physical.arc g) z.a z.b z.H⁻¹ (Orbit.speed z true t) t := by
  rw [run,wx,wy,read,read,show (Physical.arc g).θ=Orbit.θ g true from rfl,
    Physical.at_u,Physical.at_velocity]
  exact Physical.follows g t

def radialP (p : Arc) (t : ℝ) := (p.x t*read p G t+p.y t*read p (U*u) t)/3
def bearingP (p : Arc) (t : ℝ) := (p.x t*read p (U*u) t-p.y t*read p G t)/3

def radialD (p : Arc) (a b t : ℝ) :=
  (dx p a b t*read p G t+dy p a b t*read p (U*u) t)/3
def bearingD (p : Arc) (a b t : ℝ) :=
  (dx p a b t*read p (U*u) t-dy p a b t*read p G t)/3

variable {a b} {ε m t : ℝ} (h : run p a b ε m t)
include h

theorem radial_d : HasDerivAt (radialP p) (m*(radialD p a b t+
    p.phaseSpeed ε t*(p.sample W t-2*p.x t/3))) t := by
  apply (((h.dx.mul (p.from_phase h G_d)).add
    (h.dy.mul (p.from_phase h Uu_d))).div_const 3).congr_deriv
  simp only [radialD,dx,dy,read,Arc.sample,W,L,at_mul,at_sub,at_1,at_add,at_pow,at_scale]
  linear_combination -m*p.x t*p.phaseSpeed ε t*(oval_wave (p.θ t))

theorem bearing_d : HasDerivAt (bearingP p) (m*(bearingD p a b t+
    p.phaseSpeed ε t*(p.sample R t-p.y t/3))) t := by
  apply (((h.dx.mul (p.from_phase h Uu_d)).sub
    (h.dy.mul (p.from_phase h G_d))).div_const 3).congr_deriv
  simp only [bearingD,dx,dy,read,Arc.sample,R,L,at_mul,at_sub,at_1,at_add,at_pow,at_scale]
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.actual
#print axioms ClosedSimilarity.Limits.Selected.Gap.radial_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.bearing_d
