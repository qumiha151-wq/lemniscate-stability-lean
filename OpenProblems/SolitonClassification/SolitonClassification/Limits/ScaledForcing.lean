import SolitonClassification.Limits.CircleInput

/-! # Encode both force errors as smooth functions with values in the phase algebra -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def correct (q : Quad) (p : Body) (k : Forcing) :=
  wr k*q.correction.dx p.1.1 p.1.2+wi k*q.correction.dy p.1.1 p.1.2

def errR (p : Body) (k : Forcing) :=
  p.2.1 • ((2*p.1.1) • wr k-(2*p.1.2) • wi k)+k.1 • (wr k*A+wi k*B)+
  (k.1^2/p.2.1) • correct realSource p k

def errI (p : Body) (k : Forcing) :=
  p.2.1 • ((2*p.1.2) • wr k+(2*p.1.1) • wi k)+k.1 • (wr k*C+wi k*E)+
  (k.1^2/p.2.1) • correct imagSource p k

theorem errR_at (p : Arc) (k : Forcing) (m t : ℝ) :
    atPhase (errR (body (p.x t) (p.y t) (p.w t) m) k) (p.θ t)=
      p.errorRe k.1 (atPhase (wr k) (p.θ t)) (atPhase (wi k) (p.θ t)) t := by
  simp only [errR,correct,at_add,at_sub,at_scale,at_mul,body,Arc.errorRe,Arc.change,Arc.sample]

theorem errI_at (p : Arc) (k : Forcing) (m t : ℝ) :
    atPhase (errI (body (p.x t) (p.y t) (p.w t) m) k) (p.θ t)=
      p.errorIm k.1 (atPhase (wr k) (p.θ t)) (atPhase (wi k) (p.θ t)) t := by
  simp only [errI,correct,at_add,at_scale,at_mul,body,Arc.errorIm,Arc.change,Arc.sample]

theorem unforced (p : Body) : errR p 0=0 ∧ errI p 0=0 := by
  simp [errR,errI,wr,wi]

theorem errors_cd {p : Input} (h : height p≠0) :
    ContDiffAt ℝ ω (fun v : Input => errR v.1.1 v.2) p ∧
    ContDiffAt ℝ ω (fun v : Input => errI v.1.1 v.2) p := by
  unfold height at h
  unfold errR errI correct Quad.dx Quad.dy wr wi
  constructor <;> fun_prop (disch:=assumption)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.errR_at
#print axioms ClosedSimilarity.Limits.Selected.Response.errI_at
#print axioms ClosedSimilarity.Limits.Selected.Response.unforced
#print axioms ClosedSimilarity.Limits.Selected.Response.errors_cd
