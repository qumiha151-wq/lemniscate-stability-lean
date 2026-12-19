import SolitonClassification.Limits.PhaseInversion

/-! # Choose the positive crest as the zero of phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def mW : Wave := roll (fun t => M (t+crest)) (M_c.comp (continuous_id.add_const _))
  (fun t => by dsimp;rw [add_right_comm,M_p _])

def vW : Wave := roll (fun t => V (t+crest)) (V_c.comp (continuous_id.add_const _))
  (fun t => by dsimp;rw [add_right_comm,V_p _])

theorem at_m (x : ℝ) : atPhase mW x=M (x+crest) := roll_at x

theorem at_v (x : ℝ) : atPhase vW x=V (x+crest) := roll_at x

theorem reflect_m : reflect mW=mW := by
  apply wave_ext
  intro x
  rw [reflect_at,at_m,at_m]
  simpa only [phase,one_mul] using (wave_reverse 1 x).1

theorem reflect_v : reflect vW= -vW := by
  apply wave_ext
  intro x
  change atPhase (reflect vW) x= -atPhase vW x
  rw [reflect_at,at_v,at_v]
  simpa only [phase,one_mul] using (wave_reverse 1 x).2

theorem reflect_one : reflect 1=1 := rfl
theorem reflected_mul (f g : Wave) : reflect (f*g)=reflect f*reflect g := rfl
theorem reflected_pow (f : Wave) (n : ℕ) : reflect (f^n)=(reflect f)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,reflect_one]
  | succ _ ih => rw [pow_succ,reflected_mul,ih,pow_succ]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.reflect_m
#print axioms ClosedSimilarity.Limits.Branch.reflect_v
