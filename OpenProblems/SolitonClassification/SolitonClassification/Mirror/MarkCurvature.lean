import SolitonClassification.Mirror.MarkedLevels

/-! # Exact curvature sign and zero derivative at the opposite mark -/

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

theorem half_crests (m : ℕ) :
    M (phase m+crest)=(-1:ℝ)^m ∧ V (phase m+crest)=0 := by
  induction m with
  | zero => simpa [phase] using crest_data
  | succ m ih =>
    rw [show phase (m+1)+crest=phase m+crest+cycle/2 by unfold phase;push_cast;ring,
      (half_motion _).1,(half_motion _).2,ih.1,ih.2,pow_succ]
    simp

variable (p : Journey)

theorem start_crest : p.k 0=p.R*√2 ∧ p.v 0=0 := by
  simp only [Journey.k,Journey.v,Function.comp_apply,Journey.curvature,Journey.slope,
    Journey.amp,Journey.U0,Journey.v0,U,at_scale,at_m,at_v,p.parameter_zero,
    p.phase_eq,mul_zero,zero_add,p.w_zero,Real.sqrt_one,mul_one,crest_data.1,crest_data.2,and_self]

theorem end_crest : p.k (p.length/2)=p.amp 1*(√2*(-1)^p.j) ∧ p.v (p.length/2)=0 := by
  rw [←p.clock_one]
  simp only [Journey.k,Journey.v,Function.comp_apply,Journey.curvature,Journey.slope,
    Journey.U0,Journey.v0,U,at_scale,at_m,at_v,Journey.parameter,p.clock.symm_apply_apply,
    p.phase_eq,mul_one,(half_crests _).1,(half_crests _).2,mul_zero,and_self]

theorem end_sign : 0<(-1:ℝ)^p.j*p.k (p.length/2) := by
  have i : ((-1:ℝ)^p.j)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [(end_crest p).1,show (-1:ℝ)^p.j*(p.amp 1*(√2*(-1)^p.j))=
    p.amp 1*√2*((-1:ℝ)^p.j)^2 by ring,i,mul_one]
  exact mul_pos (p.amp_pos _) (by positivity)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.start_crest
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.end_crest
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.end_sign
