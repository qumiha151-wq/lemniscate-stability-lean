import SolitonClassification.Limits.PhaseField

/-! # Recover the phase equation from the physical profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

variable {p : Profile}

def state (p : Profile) (t : ℝ) : State :=
  (p.along t,p.across t,p.slow.w t,p.a,p.b)

def small (p : Profile) := 1/(2*p.slow.rate)

theorem raw_eq {t : ℝ} (h : 0<p.slow.w t) :
    raw (p.slow.m t) (p.slow.v t) (state p t) =
      triple (p.a*p.slow.cosine t+p.b*p.slow.v t+p.across t*p.slow.twist t)
        (p.b*p.slow.cosine t-p.a*p.slow.v t-p.along t*p.slow.twist t) (p.slow.v t*p.slow.F t) := by
  simp only [raw,load,X,Y,W,A,B,state,Motion.twist,Motion.cosine]
  rw [←Motion.cosine,←p.normal_load h]

theorem state_d {t : ℝ} (h : 0<p.slow.w t) :
    HasDerivAt (state p) (raw (p.slow.m t) (p.slow.v t) (state p t)) t := by
  rw [raw_eq h]
  exact (p.along_d h).prodMk ((p.across_d h).prodMk ((p.slow.w_d h).prodMk
    ((hasDerivAt_const t p.a).prodMk (hasDerivAt_const t p.b))))

theorem speed_eq {t : ℝ} (h : 0<p.slow.w t) :
    speed (small p) (p.slow.m t) (p.slow.v t) (state p t)=p.slow.speed t := by
  rw [p.slow.speed_eq,speed,small,load]
  change √(p.slow.w t)-_ * _ * (-p.along t*p.slow.v t-p.across t*p.slow.cosine t)/p.slow.w t=_
  rw [←p.normal_load h]

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.state_d
#print axioms ClosedSimilarity.Limits.Phased.speed_eq
