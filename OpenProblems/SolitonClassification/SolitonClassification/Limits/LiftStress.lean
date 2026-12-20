import SolitonClassification.Limits.ExactSupportRule

/-! # Recover the lifted direction of the elastic stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

include g in
theorem direction_d (t : ℝ) :
    HasDerivAt p.slow.e ((p.slow.twist t:ℂ)*Complex.I*p.slow.e t) t := by
  have eq : p.slow.e=(fun u => ((p.slow.cosine u:ℂ)+(p.slow.v u:ℂ)*Complex.I)*p.slow.T u) := by
    funext u
    rw [p.slow.frame (g.live u),Motion.cosine,Complex.ofReal_pow]
  rw [eq]
  apply ((((p.slow.cosine_d (g.live t)).ofReal_comp).add
    (((p.slow.v_relative (g.live t)).ofReal_comp).mul_const Complex.I)).mul
    (p.slow.dT t)).congr_deriv
  simp only [Pi.add_apply,Motion.relative]
  push_cast
  linear_combination (p.slow.v t:ℂ)*(p.slow.h*p.slow.K t-p.slow.twist t)*p.slow.T t*Complex.I_sq

theorem untwist (t : ℝ) :
    HasDerivAt (fun u => spin (-(arc g).ψ u)*p.slow.e u) 0 t := by
  apply (((((cumulative_d (twist_cont g) t).neg.ofReal_comp).mul_const Complex.I).cexp).mul
    (direction_d g t)).congr_deriv
  push_cast
  ring

theorem direction (t : ℝ) :
    p.slow.e t=spin ((arc g).ψ t)*p.slow.e 0 := by
  have e := is_const_of_deriv_eq_zero (fun t => (untwist g t).differentiableAt)
    (fun t => (untwist g t).deriv) t 0
  have i : (arc g).ψ 0=0 := by simp [arc,cumulative]
  rw [i,neg_zero,spin_zero,one_mul] at e
  rw [←e,←mul_assoc,←spin_add,add_neg_cancel,spin_zero,one_mul]

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.direction_d
#print axioms ClosedSimilarity.Limits.Selected.Physical.direction
