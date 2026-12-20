import SolitonClassification.Mirror.CurvaturePeriodsExact

/-! # The two scalar mirror conditions from the intrinsic force law -/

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

def NormalMark (p : Profile) (s : ℝ) := p.c.v s=0 ∧ p.c.tangentSupport s=0

variable {p : Profile} {s : ℝ} (e : EvenAt p.c.k s)
include e

theorem support_swap (x : ℝ) :
    p.c.tangentSupport (s-x)= -p.c.tangentSupport (s+x) ∧
    p.c.normalSupport (s-x)=p.c.normalSupport (s+x) ∧
    p.c.v (s-x)= -p.c.v (s+x) := by
  have u := (reverse e).frame (s+x)
  have v := (reverse e).slope (s+x)
  rw [show 2*s+ -1*(s+x)=s-x by ring] at u v
  norm_num at u v
  exact ⟨u.1.symm,u.2.symm,by linarith⟩

theorem normal_mark : NormalMark p s := by
  obtain ⟨x,_,y⟩ := support_swap e 0
  rw [sub_zero,add_zero] at x y
  exact ⟨by linarith,by linarith⟩

omit e in
theorem unit_tangent (p : Profile) (s : ℝ) : ‖p.T s‖=1 :=
  p.c.lowBendingCurve.tangent_unit _

omit e in
theorem turn_tangent (p : Profile) (s : ℝ) :
    HasDerivAt p.T ((p.c.k s:ℂ)*(Complex.I*p.T s)) s :=
  p.c.lowBendingCurve.tangent_deriv _

theorem reversed_frame (x : ℝ) : p.T (s-x)=p.T s^2*conj (p.T (s+x)) := by
  let f (t : ℝ) := p.T (s-t)*p.T (s+t)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((turn_tangent p _).scomp t ((hasDerivAt_id' t).const_sub s)).mul
      ((turn_tangent p _).scomp t ((hasDerivAt_id' t).const_add s))).congr_deriv
    simp only [Function.comp_apply,neg_smul,one_smul,e t]
    ring
  have k := ShapeMoments.Shooting.constant_complex d x
  simp only [f,sub_zero,add_zero,←sq] at k
  rw [←k,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_tangent,
    one_pow,Complex.ofReal_one,mul_one]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.normal_mark
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.reversed_frame
