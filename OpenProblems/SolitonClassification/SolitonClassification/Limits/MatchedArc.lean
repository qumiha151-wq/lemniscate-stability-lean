import SolitonClassification.Limits.MatchedClock

/-! # The crest section determines the translation of physical arclength -/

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

theorem length_rate (x : ℝ) :
    p.A*(p.slow.speed (g.time x))⁻¹=r.speed (p.slow.rate*x)*p.slow.rate := by
  have i := rel_pos g
  rw [a.speed,ArcData.speed,a.amplitude,inv_div]
  field_simp
  linear_combination -p.A*lapse r.z (p.slow.rate*x)*a.scaled.link

theorem arc (x : ℝ) :
    p.arcAt (g.time x)=r.clock (p.slow.rate*x)+p.arcAt (g.time 0) := by
  let f := (p.arcAt ∘ g.time)-(r.arc ∘ (fun t => p.slow.rate*t))
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((p.arcAt_d _).comp t (g.time_d t)).sub
      ((r.arc_d _).comp t (hasDerivAt_const_mul p.slow.rate))).congr_deriv
    rw [a.length_rate,sub_self]
  have j := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) x 0
  simp only [f,Pi.sub_apply,Function.comp_apply,mul_zero,←r.clock_eq,r.clock_zero,sub_zero] at j
  exact sub_eq_iff_eq_add'.mp j

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.arc
