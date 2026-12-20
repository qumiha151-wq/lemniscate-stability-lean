import SolitonClassification.Reflection.Subquadratic

/-! # Every radius in the limiting annulus is already swept by one quadrant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Rings
open Axes Oval

def annulus (a : ℝ) := {z : ℂ | ‖z‖∈Icc (D*a) D}

theorem rotate_norm (θ : ℝ) (x : ℂ) : ‖spin θ*x‖=‖x‖ := by
  rw [norm_mul,spin_unit,one_mul]

theorem rotate_dist (θ : ℝ) (x y : ℂ) :
    dist (spin θ*x) (spin θ*y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←mul_sub,rotate_norm]

theorem rotate_to {x y : ℂ} (h : ‖x‖=‖y‖) : ∃ θ : ℝ, spin θ*x=y := by
  refine ⟨y.arg-x.arg,?_⟩
  calc
    _=spin (y.arg-x.arg)*((‖x‖:ℂ)*spin x.arg) := by rw [show (‖x‖:ℂ)*spin x.arg=x from
      Complex.norm_mul_exp_arg_mul_I x]
    _=(‖y‖:ℂ)*(spin (y.arg-x.arg)*spin x.arg) := by rw [h];ring
    _=y := by rw [spin_sub];exact Complex.norm_mul_exp_arg_mul_I y

theorem sweep {a : ℝ} (b : 0<a) {z : ℂ} (h : z∈annulus a) :
    ∃ t∈Icc (0:ℝ) 1, ∃ θ : ℝ, spin θ*(Oval.trace a t)=z := by
  have u : ‖z‖∈Icc ‖Oval.trace a 0‖ ‖Oval.trace a 1‖ := by
    rw [trace_zero b,trace_one b,norm_mul,norm_neg,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos D_pos b),
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]
    exact h
  obtain ⟨x,v,w⟩ := intermediate_value_Icc zero_le_one (trace_c b).norm.continuousOn u
  exact ⟨x,v,rotate_to w⟩

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.sweep
