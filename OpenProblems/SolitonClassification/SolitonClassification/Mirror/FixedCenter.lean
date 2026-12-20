import SolitonClassification.Mirror.MappedFrame

/-! # A similarity of two nonconstant closed profiles sends one center to the other -/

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

open ShapeMoments.Shooting

theorem recover_vector (p : Profile) (x : ℝ) : p.X x=projection p x*p.T x :=
  p.reconstruct _

theorem mirror_mul (j : Bool) (a b : ℂ) : mirror j (a*b)=mirror j a*mirror j b := by
  cases j <;> simp [mirror]

variable {p q : Profile} {j : Bool} {z b : ℂ}

theorem MapsImage.center (k : MapsImage p q j z b) : b=0 := by
  obtain ⟨s,r,_,e,d⟩ := lifted k
  have v : q.X 0=z*mirror j (p.X (s+r*0)) := by
    rw [recover_vector,recover_vector p,lifted_tangent e,mirror_mul,←lifted_projection d]
    ring
  have w := congrFun e 0
  simp only [Function.comp_apply,sim,label] at w
  exact add_left_cancel ((w.symm.trans v).trans (add_zero _).symm)

theorem MapsImage.generator (k : MapsImage p q j z b) :
    ‖z‖^4*q.a=p.a ∧ ‖z‖^4*q.b=sense j*p.b := by
  obtain ⟨_,r,e,_,d⟩ := lifted k
  have x : ‖z‖^4*r^4=1 := by
    rw [show r^4=|r|^4 from (show Even (4:ℕ) by decide).pow_abs _ |>.symm,
      ←mul_pow,e,mul_one_div_cancel (norm_ne_zero_iff.mpr k.1),one_pow]
  rw [d.dilation,d.rotation,←mul_assoc,x,one_mul,←mul_assoc,←mul_assoc,x,one_mul]
  exact ⟨rfl,rfl⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.MapsImage.center
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.MapsImage.generator
