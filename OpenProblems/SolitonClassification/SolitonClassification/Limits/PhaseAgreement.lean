import SolitonClassification.Limits.SingleProfile

/-! # Two identical phase trajectories have the same clock and curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

structure Agreement {p q : Profile} (g : p.slow.Chart) (k : q.slow.Chart) : Prop where
  peak : p.H=q.H
  eqn : path p g=path q k

namespace Agreement
variable {p q : Profile} {g : p.slow.Chart} {k : q.slow.Chart} (a : Agreement g k)
include a

theorem scale : p.A=q.A := by rw [Profile.A,Profile.A,a.peak]

theorem rate : p.slow.rate=q.slow.rate := by rw [Profile.rate_eq,Profile.rate_eq,a.peak]

theorem wave (t : ℝ) :
    p.slow.m (g.time t)=q.slow.m (k.time t) ∧ p.slow.v (g.time t)=q.slow.v (k.time t) ∧
    p.slow.w (g.time t)=q.slow.w (k.time t) := by
  simp only [g.position,k.position,g.velocity,k.velocity,Motion.phaseAt,a.rate,true_and]
  exact congrArg W (congrFun a.eqn t)

theorem clock (t : ℝ) : p.slow.speed (g.time t)=q.slow.speed (k.time t) := by
  rw [←speed_eq (p:=p) (g.live _),←speed_eq (p:=q) (k.live _),
    (a.wave t).1,(a.wave t).2.1,small,small,a.rate]
  exact congrArg (speed _ _ _) (congrFun a.eqn t)

theorem curvature (t : ℝ) : p.slow.K (g.time t)=q.slow.K (k.time t) := by
  have r : p.slow.r (g.time t)=q.slow.r (k.time t) := by rw [Motion.r,Motion.r,(a.wave t).2.2]
  have i := (a.wave t).1
  rw [Motion.m,Motion.m,r] at i
  exact (div_left_inj' (q.slow.r_pos (k.live _)).ne').mp i

end Agreement

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Agreement.clock
#print axioms ClosedSimilarity.Limits.Phased.Agreement.curvature
