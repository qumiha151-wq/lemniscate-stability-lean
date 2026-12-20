import SolitonClassification.Mirror.GeneratorDifference

/-! # Exact generator recovery for every nonconstant closed similarity profile -/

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

namespace Change
open ShapeMoments.Shooting
variable {p q : Profile} {δ s r : ℝ} (h : Change p q δ s r)
include h

theorem dilation : q.a=r^4*p.a := by
  obtain ⟨t,d⟩ : ∃ t, q.c.k t≠0 := not_forall.mp (fun f => q.varies ⟨0,f⟩)
  have e := (h.invariant (t+q.c.period)).trans (h.invariant t).symm
  rw [q.c.periodic_k t] at e
  have v := mul_left_cancel₀ d e
  rw [h.affine,h.affine t] at v
  apply mul_right_cancel₀ q.c.period_pos.ne'
  linear_combination v

theorem vanishes (t : ℝ) : difference p q s r t=0 := by
  have y (x : ℝ) : difference p q s r x=difference p q s r 0 := by
    rw [h.affine,h.dilation,sub_self,zero_mul,add_zero]
  rw [y]
  by_contra b
  refine q.varies ⟨(q.b-r^4*δ*p.b)/difference p q s r 0,fun x => (eq_div_iff b).mpr ?_⟩
  rw [←y x,h.invariant]

theorem rotation : q.b=r^4*δ*p.b := by
  have e := h.invariant 0
  rw [h.vanishes,mul_zero] at e
  exact sub_eq_zero.mp e.symm

theorem along (t : ℝ) : companion q t=r^3*companion p (s+r*t) :=
  sub_eq_zero.mp (h.vanishes t)

end Change

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.dilation
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.rotation
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.along
