import SolitonClassification.Limits.ArclengthFrenet

/-! # A single cycle returns the support and turns the position and frame together -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def headingAt := r.heading ∘ r.phaseAt

theorem heading_cont : Continuous r.headingAt :=
  (waveAngle_c.add (continuous_iff_continuousAt.mpr fun t => (r.psi_d t).continuousAt)).comp
    r.phaseAt.continuous

theorem heading_step (s : ℝ) : r.headingAt (s+r.length)=r.headingAt s+r.turn := by
  simp only [headingAt,Function.comp_apply,r.phase_step,heading,waveAngle_p _,r.psi_step,add_assoc]

theorem tangent_step (s : ℝ) : r.tangent (s+r.length)=spin r.turn*r.tangent s := by
  rw [tangent,Function.comp_apply,Function.comp_apply,direction_eq,direction_eq]
  change spin (r.headingAt _)=_*spin (r.headingAt _)
  rw [r.heading_step,spin_add,mul_comm]

theorem curve_step (s : ℝ) : r.curve (s+r.length)=spin r.turn*r.curve s := by
  simp only [curve,Function.comp_apply,r.phase_step,point,offset,chi,eta,at_p _ _,r.basis_step]
  ring

theorem k_step : Function.Periodic r.k r.length := by
  intro s
  simp only [k,Function.comp_apply,r.phase_step,curvature,u,at_p _ _,
    add_right_comm (r.phaseAt s) cycle,M_p _]

theorem v_step : Function.Periodic r.v r.length := by
  intro s
  simp only [v,Function.comp_apply,r.phase_step,slope,u,at_p _ _,
    add_right_comm (r.phaseAt s) cycle,V_p _]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.heading_step
#print axioms ClosedSimilarity.Limits.Branch.ArcData.curve_step
#print axioms ClosedSimilarity.Limits.Branch.ArcData.k_step
