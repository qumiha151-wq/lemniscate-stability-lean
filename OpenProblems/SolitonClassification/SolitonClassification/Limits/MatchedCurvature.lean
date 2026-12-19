import SolitonClassification.Limits.MatchedArc

/-! # Matching in phase gives equality of curvature on the whole real line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Fitted
variable {p : Profile} {g : p.slow.Chart} {r : ArcData} (a : Fitted g r)
include a

theorem curvature (x : ℝ) :
    p.c.k (p.arcAt (g.time x))=r.curvature (p.slow.rate*x) := by
  have y : p.slow.w (g.time x)=(relativeScale g/u r.z (p.slow.rate*x))^2 :=
    congrArg W (congrFun a.agrees x)
  have i := (div_eq_iff (p.slow.r_pos (g.live _)).ne').mp (g.position x)
  change p.c.k (p.arcAt (g.time x))/p.A= _ at i
  rw [Motion.r,y,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
    Real.sqrt_sq (div_pos (rel_pos g) (a.scaled.up _)).le] at i
  rw [(div_eq_iff p.Ap.ne').mp i,ArcData.curvature,a.amplitude,Motion.phaseAt]
  ring

theorem shifted (s : ℝ) : p.c.k (s+p.arcAt (g.time 0))=r.k s := by
  let x := r.phaseAt s/p.slow.rate
  have w : p.slow.rate*x=r.phaseAt s := mul_div_cancel₀ _ p.slow.rate_pos.ne'
  have d := a.curvature x
  rw [a.arc,w,ArcData.phaseAt,r.clock.apply_symm_apply] at d
  exact d

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.shifted
