import SolitonClassification.Cycles.ShapeNumber

/-! # The inverse arclength clock works uniformly for all positive axis ratios, including one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

open Reflection.Timing

def lens (t : ℝ) := Function.invFun (lengthAt t)
def outline (t s : ℝ) := Oval.ellipse t (lens t s)

theorem length_strict {t : ℝ} (i : 0<t) : StrictMono (lengthAt t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(length_d _ _).deriv]
  exact div_pos (Bearing.weight i _) omega0_pos

theorem angle_read {Y W : ℝ → ℂ} (a : Trace Y W) (e : Ellipse Y W) (s : ℝ) :
    lens (ratio Y) s=angleFrom W 0 s := by
  have k : spanAt W 0=univ := by
    rw [spanAt,show {x | 0<‖W x‖}=univ from eq_univ_of_forall e.live,connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  let g x := lengthAt (ratio Y) (angleFrom W 0 x)-x
  have d (x : ℝ) : HasDerivAt g 0 x := by
    have v := a.angle_d (e.live 0) (show x∈spanAt W 0 by rw [k];trivial)
    apply (((length_d _ _).comp x v).sub (hasDerivAt_id' x)).congr_deriv
    rw [angular,←e.weight]
    have := omega0_pos
    have := radius_pos (e.live x)
    field_simp
    ring
  have b := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) s 0
  have y : lengthAt (ratio Y) (angleFrom W 0 s)=s := by
    apply sub_eq_zero.mp
    simpa only [g,angle_self,sub_zero,show lengthAt (ratio Y) 0=0 by
      simp [lengthAt,cumulative]] using b
  exact (congrArg (lens (ratio Y)) y.symm).trans
    (Function.leftInverse_invFun (length_strict e.ratio_bounds.1).injective _)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.length_strict
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.angle_read
