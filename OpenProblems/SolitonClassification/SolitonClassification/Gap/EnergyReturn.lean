import SolitonClassification.Gap.CorrectedComplex

/-! # The cubic correction preserves the exact endpoint multiplier -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


theorem sample_period (F : ℝ → ℝ → Wave) : Function.Periodic (s.A.sample F) s.l := by
  intro t
  rw [Arc.sample,s.shift.x t,s.shift.y t]
  exact s.shift.waves _ t

theorem core_period : Function.Periodic s.core s.l := by
  intro t
  simp only [core,localPair,weight,gain,point,part₁,part₂,liftForce,antitilt,third,
    reverseSample,s.shift.w t,s.shift.x t,s.shift.y t,s.sample_period _ t,s.shift.waves _ t]

theorem phase_unit (t : ℝ) : ‖s.phase t‖=1 := by simp [phase,spin,Complex.norm_exp]

theorem phase_sq (t : ℝ) : conj (s.phase t)*s.phase t=1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,s.phase_unit,one_pow,Complex.ofReal_one]

theorem E_norm (t : ℝ) : ‖s.E t‖=‖s.core t‖ := by rw [s.E_eq,norm_mul,s.phase_unit,one_mul]

theorem E_return : s.E s.l=spin (2*s.α)*s.E 0 := by
  have w := s.core_period 0
  rw [zero_add] at w
  have j : 2*s.A.ψ s.l=2*s.α+2*s.A.ψ 0 := by linarith only [s.shift.turn]
  rw [s.E_eq,s.E_eq,w,phase,phase,j,spin_add,mul_assoc]

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.core_period
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.E_return
