import SolitonClassification.Limits.StressClock

/-! # Identify both components of the transport including the rotation terms -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def rot (p : Circuit) (o : Bool) := sign o*p.b

theorem X_d (o : Bool) (t : ℝ) : D p o t (X p o)
    (read g o t (frame g).dx+rot p o*read g o t V₀) := by
  apply (divide_d g o ((p.along_d (g.live t)).const_mul (sign o))).change
  rw [Frame.dx,map_add,map_sub,map_smul,map_mul,map_smul,map_mul,smul_eq_mul,smul_eq_mul,
    Frame.R,map_mul,read_Z,read_U,read_V,read_x,read_y,X,Y,rot,
    show (frame g).a=p.a from rfl,Motion.twist,←root_sq]
  have := s_pos g t
  rw [←mul_assoc,sign_mul,one_mul]
  field_simp
  linear_combination -2*p.b*p.slow.v t*s p t^2*sign_mul o

theorem Y_d (o : Bool) (t : ℝ) : D p o t (Y p)
    (read g o t (frame g).dy+rot p o*read g o t U) := by
  apply (divide_d g o (p.across_d (g.live t))).change
  rw [Frame.dy,map_add,map_sub,map_mul,map_smul,map_smul,map_mul,smul_eq_mul,smul_eq_mul,
    Frame.R,map_mul,read_Z,read_U,read_V,read_x,read_y,X,Y,rot,
    show (frame g).a=p.a from rfl,Motion.twist,←root_sq]
  have := s_pos g t
  field_simp
  ring

theorem energy_d (o : Bool) (t : ℝ) : D p o t (energy p o)
    (read g o t (frame g).dE+rot p o*read g o t ((2:ℝ) • (frame g).Z)) := by
  apply ((((X_d g o t).power 2).add ((Y_d g o t).power 2)).add
    (D.const p o t (3*p.a*γ))).change
  simp only [Frame.dx,Frame.dy,Frame.dE,Frame.c,Frame.Z,show (frame g).a=p.a from rfl,
    map_add,map_mul,map_sub,map_smul,smul_eq_mul,read_x,read_y,read_E,energy,map_one]
  ring

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.X_d
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.Y_d
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.energy_d
