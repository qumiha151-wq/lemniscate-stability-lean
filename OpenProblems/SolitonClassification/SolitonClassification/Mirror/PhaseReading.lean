import SolitonClassification.Mirror.MarkedSelection

/-! # Recovering the Bernoulli angle on the circle from two oscillator coordinates -/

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

open BernoulliGeometry

theorem angle_order : StrictMono BernoulliGeometry.angle := by
  intro x y i
  apply arc_strictMono.lt_iff_lt.mp
  rwa [arc_angle,arc_angle]

theorem read_cos (s : ℝ) : cos (BernoulliGeometry.angle s)*(1+M s^2)=V s := by
  rw [M,height,div_pow,root_sq,V,BernoulliGeometry.slope]
  field_simp
  linear_combination 3*cos (BernoulliGeometry.angle s)*sin_sq_add_cos_sq (BernoulliGeometry.angle s)

theorem read_spin {s t : ℝ} (h : M s=M t) (k : V s=V t) :
    spin (BernoulliGeometry.angle s)=spin (BernoulliGeometry.angle t) := by
  have i : cos (BernoulliGeometry.angle s)=cos (BernoulliGeometry.angle t) := by
    apply mul_right_cancel₀ (show 1+M t^2≠0 by positivity)
    rw [read_cos,←h,read_cos,k]
  have j : sin (BernoulliGeometry.angle s)=sin (BernoulliGeometry.angle t) := by
    simp only [M,height] at h
    rw [show root (BernoulliGeometry.angle s)=root (BernoulliGeometry.angle t) by rw [root,root,i]] at h
    exact (div_left_inj' (root_pos _).ne').mp h
  rw [spin_eq,spin_eq,i,j]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.read_cos
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.read_spin
