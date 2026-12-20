import SolitonClassification.Limits.CurveForcing

/-! # The corrected potential returns at every origin of a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

variable {u : ℝ} (i : p.SupportLap u) (j : HalfReturn p u)
include i

theorem view_return (t : ℝ) :
    (viewArc g).x (t+u)=(viewArc g).x t ∧
    (viewArc g).y (t+u)=(viewArc g).y t ∧
    (viewArc g).w (t+u)=(viewArc g).w t := by
  simp only [view_x,view_y,view_w,p.along_period i t,p.across_period i t,p.w_period i t,
    and_self]

theorem sampled_return (t : ℝ) (f : Wave) :
    atPhase f ((viewArc g).θ (t+u))=atPhase f ((viewArc g).θ t) :=
  Exponential.Orbit.phase_period (p.transfer g) true f (p.circuit_lap i) t

include j

theorem spin_return (t : ℝ) :
    spin (2*(viewArc g).ψ (t+u))=spin (2*(viewArc g).ψ t) := by
  have h := p.direction_sub (g.live t) (g.live (t+u))
  rw [p.heading_step i,add_sub_cancel_left] at h
  obtain ⟨n,s⟩ := j
  have k : spin (p.totalTurn u)^2=1 := by
    rw [sq,←spin_add,s,spin_integral]
    exact ⟨n,by ring⟩
  rw [viewArc,p.arc_axis,p.arc_axis,h,mul_assoc,mul_pow,k,one_mul]

theorem potential_period (q : ℝ) :
    Function.Periodic (potential (viewArc g) q p.H) u := by
  intro t
  obtain ⟨x,y,w⟩ := view_return g i t
  simp only [potential,Arc.argument,Selected.corrected,coreRe,coreIm,
    x,y,w,spin_return g i j t,sampled_return g i t]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.view_return
#print axioms ClosedSimilarity.Limits.Profile.spin_return
#print axioms ClosedSimilarity.Limits.Profile.potential_period
