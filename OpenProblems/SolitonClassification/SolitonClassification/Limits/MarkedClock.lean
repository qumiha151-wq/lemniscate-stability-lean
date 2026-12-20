import SolitonClassification.Limits.ClockTransfer

/-! # Recover the phase lapse from the actual derivative without a series expansion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

def viewArc := Physical.arc (p.transfer g)

theorem view_x (t : ℝ) : (viewArc g).x t=p.along t/√(p.slow.w t) := p.arc_x _ _
theorem view_y (t : ℝ) : (viewArc g).y t=p.across t/√(p.slow.w t) := p.arc_y _ _
theorem view_w (t : ℝ) : (viewArc g).w t=p.slow.w t := congrFun p.circuit_w t
theorem view_θ (t : ℝ) : (viewArc g).θ (g.time t)=p.slow.rate*t := p.transfer_phase _ _

theorem view_rate (t : ℝ) :
    HasDerivAt (viewArc g).θ (p.slow.rate*p.slow.speed t) t := by
  have j : (viewArc g).θ=fun t => p.slow.rate*g.time.symm t := by
    funext x
    simpa only [g.time.apply_symm_apply] using view_θ g (g.time.symm x)
  rw [j];exact (g.derivative t).const_mul _

theorem view_speed (t : ℝ) :
    p.H⁻¹*(viewArc g).phaseSpeed p.H⁻¹ t=√(p.slow.w t)*p.slow.speed t := by
  have v := (view_rate g t).unique (Physical.follows (p.transfer g) t).dθ
  rw [p.rate_eq,p.arc_speed,p.mark] at v
  change p.H/√2*p.slow.speed t=1/√(p.slow.w t)*(viewArc g).phaseSpeed p.H⁻¹ t/√2 at v
  have i := p.Hp
  have j := Real.sqrt_pos.mpr (g.live t)
  field_simp at v ⊢
  linarith only [v]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.view_rate
#print axioms ClosedSimilarity.Limits.Profile.view_speed
