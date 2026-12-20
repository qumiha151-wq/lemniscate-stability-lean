import SolitonClassification.Reflection.ReflectedFrenet

/-! # One exact support return and its real heading change -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

theorem offset_p : Function.Periodic p.offset 2 := by
  intro s;rw [offset,p.x_p s,p.y_p s,offset]

theorem heading_step (s : ℝ) : p.headingAt (s+p.length)=p.headingAt s+p.turn := by
  simp only [headingAt,Function.comp_apply,p.parameter_step,heading,p.phase_step,
    waveAngle_p.nat_mul p.j _,p.ψ_step,add_assoc]

theorem curve_step (s : ℝ) : p.curve (s+p.length)=spin p.turn*p.curve s := by
  simp only [curve,Function.comp_apply,p.parameter_step,point,p.offset_p _,p.amp_p _,
    basis,p.ψ_step,spin_add]
  ring

theorem tangent_step (s : ℝ) : p.tangent (s+p.length)=spin p.turn*p.tangent s := by
  rw [p.tangent_eq,p.heading_step,spin_add,mul_comm,p.tangent_eq]

theorem k_step : Function.Periodic p.k p.length := by
  intro s
  simp only [k,Function.comp_apply,p.parameter_step,curvature,p.amp_p _,U0,p.phase_step,
    (at_p _).nat_mul p.j _]

theorem v_step : Function.Periodic p.v p.length := by
  intro s
  simp only [v,Function.comp_apply,p.parameter_step,slope,p.amp_p _,v0,p.phase_step,
    (at_p _).nat_mul p.j _]

theorem heading_zero : p.headingAt 0=0 := by
  simp only [headingAt,Function.comp_apply,p.parameter_zero,heading,p.phase_eq,mul_zero,
    waveAngle,zero_add,crest_data.2,p.ψ_zero,arcsin_zero,neg_zero]

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.curve_step
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.tangent_step
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.heading_zero
