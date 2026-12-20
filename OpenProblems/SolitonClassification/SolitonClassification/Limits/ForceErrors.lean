import SolitonClassification.Limits.ForceArc

/-! # The forcing terms depend linearly on the dilation defect and rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem X_rule (t : ℝ) :
    (arc g).sample X₁ t+ex p t=
      read g true t (frame g).dx+rot p true*read g true t Exponential.V₀ := by
  rw [Exponential.Frame.dx,map_add,map_sub,map_smul,map_mul,map_smul,map_mul,read_x,
    read_y,read_V,read_U,smul_eq_mul,smul_eq_mul,←at_W,←at_R,ex,rot,sign_true,
    show (frame g).a=p.a from rfl]
  simp only [Arc.sample,X₁,at_sub,at_add,at_scale,arc,at_u]
  ring

theorem Y_rule (t : ℝ) :
    (arc g).sample X₂ t+ey p t=
      read g true t (frame g).dy+rot p true*read g true t Exponential.U := by
  rw [Exponential.Frame.dy,map_add,map_sub,map_smul,map_mul,map_smul,map_mul,read_x,
    read_y,read_V,read_U,smul_eq_mul,smul_eq_mul,←at_W,←at_R,ey,rot,sign_true,
    show (frame g).a=p.a from rfl]
  simp only [Arc.sample,X₂,at_add,at_scale,at_neg,arc,at_velocity]
  ring

theorem twist (t : ℝ) : p.slow.twist t=speed p true t*((arc g).sample B₂ t/2) := by
  rw [show (arc g).sample B₂ t= -2*(arc g).sample R t from rfl,at_R,
    Exponential.Frame.R,map_mul,read_Z,read_U,speed,sign_true,Motion.twist,←root_sq]
  have i := s_pos g t
  field_simp

theorem phase (t : ℝ) : speed p true t*(p.slow.rate*p.slow.w t+
    read g true t (frame g).phase)=speed p true t*(arc g).phaseSpeed p.H⁻¹ t/√2 := by
  rw [Arc.phaseSpeed,p.rate_eq,at_fast,show (arc g).w t=p.slow.w t from rfl,div_inv_eq_mul]
  field_simp

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.X_rule
#print axioms ClosedSimilarity.Limits.Selected.Physical.Y_rule
#print axioms ClosedSimilarity.Limits.Selected.Physical.twist
#print axioms ClosedSimilarity.Limits.Selected.Physical.phase
