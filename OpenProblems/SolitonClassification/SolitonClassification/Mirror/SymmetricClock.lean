import SolitonClassification.Mirror.MarkRigidity

/-! # Symmetry of the phase speed around a mirror point -/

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

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

theorem stress_even : EvenAt p.slow.w x := by
  intro y
  have k := o.mirror.even
  have e : p.arcAt (x-y)=p.arcAt x-p.A*y := by rw [Profile.arcAt,Profile.arcAt];ring
  rw [p.slow_size,p.slow_size,e,p.arc_shift,Radius.stress,Radius.stress,k,
    (support_swap k _).2.2,neg_sq]

theorem speed_even : EvenAt p.slow.speed x := by
  intro y
  have k := o.mirror.even
  have e : p.arcAt (x-y)=p.arcAt x-p.A*y := by rw [Profile.arcAt,Profile.arcAt];ring
  have v : p.slow.K (x-y)=p.slow.K (x+y) := by
    change p.c.k (p.arcAt _)/_=p.c.k (p.arcAt _)/_
    rw [e,p.arc_shift,k]
  have u : p.slow.F (x-y)=p.slow.F (x+y) := by
    change p.c.force (p.arcAt _)/_=p.c.force (p.arcAt _)/_
    rw [e,p.arc_shift,load_eq,load_eq,o.pure.1,(support_swap k _).2.1,zero_mul,zero_mul]
  simp only [Motion.speed,Motion.clock,Motion.m,Motion.r,v,u,o.stress_even y]

theorem sym_clock (g : p.slow.Chart) (t : ℝ) :
    g.time.symm (x+t)+g.time.symm (x-t)=2*g.time.symm x := by
  let f y := g.time.symm (x+y)+g.time.symm (x-y)
  have d (y : ℝ) : HasDerivAt f 0 y := by
    apply (((g.derivative _).comp y ((hasDerivAt_id' y).const_add x)).add
      ((g.derivative _).comp y ((hasDerivAt_id' y).const_sub x))).congr_deriv
    rw [o.speed_even y];ring
  have u := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) t 0
  simpa only [f,add_zero,sub_zero,two_mul] using u

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.stress_even
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.sym_clock
