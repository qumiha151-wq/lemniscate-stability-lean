import SolitonClassification.Mirror.OppositeMark

/-! # Recovering the exact lifted turn between the two physical marks -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open Phased

theorem symmetric_primitive {f : ℝ → ℝ} {x : ℝ} (c : Continuous f) (k : EvenAt f x)
    (t : ℝ) : cumulative f (x+t)+cumulative f (x-t)=2*cumulative f x := by
  let g y := cumulative f (x+y)+cumulative f (x-y)
  have d (y : ℝ) : HasDerivAt g 0 y := by
    apply (((cumulative_d c _).comp y ((hasDerivAt_id' y).const_add x)).add
      ((cumulative_d c _).comp y ((hasDerivAt_id' y).const_sub x))).congr_deriv
    rw [k y];ring
  have v := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) t 0
  simpa only [g,add_zero,sub_zero,two_mul] using v

theorem Origin.half_lift {p : Profile} {x : ℝ} (o : Origin p x) {g : p.slow.Chart}
    {M : ℕ} (h : p.Runs g p.length M) :
    2*((Profile.viewArc g).ψ (sampleTime g x M 1)-(Profile.viewArc g).ψ x)=p.rotation := by
  have w := cumulative_step p (p.arcAt x-p.c.period/2)
  rw [show p.arcAt x-p.c.period/2+p.c.period=p.arcAt x+p.c.period/2 by ring] at w
  rw [o.half_time h,Profile.exact_lift,Profile.exact_lift,sub_sub_sub_cancel_right,
    Profile.heading,Profile.heading,(normal_vertical o.opposite).1,o.vertical,arcsin_zero,
    add_zero,add_zero,half_location]
  linarith [symmetric_primitive p.curvature_cont o.mirror.even (p.c.period/2)]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.half_lift
