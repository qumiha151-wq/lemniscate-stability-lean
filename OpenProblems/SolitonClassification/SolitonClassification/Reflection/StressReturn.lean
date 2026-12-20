import SolitonClassification.Reflection.CountReflections

/-! # Recovering the full stress from physical curvature -/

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

namespace Journey
variable (p : Journey)

theorem stress_eq {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) (s : ℝ) :
    Radius.stress (p.closed i j) s=p.R^2*p.arc.w (p.parameter s) := by
  change √((p.k s^2/2)^2+p.v s^2)=_
  rw [←p.amp_sq]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),k,v,Function.comp_apply,Function.comp_apply,curvature,slope,
    mul_pow,p.U_identity]
  linear_combination p.amp (p.parameter s)^4*p.v_identity (p.parameter s)

theorem section_stress {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    Radius.stress (p.closed i j) 0=p.R^2 := by
  rw [p.stress_eq,p.parameter_zero,p.w_zero,mul_one]

theorem max_exists {n : ℕ} (i : 0<n) (j : spin (n*p.turn)=1) :
    ∃ x, ∀ t, Radius.stress (p.closed i j) t≤Radius.stress (p.closed i j) x := by
  have c : Continuous p.v := continuous_iff_continuousAt.mpr fun s => (p.v_deriv s).continuousAt
  apply Pitch.peak _ _ p.length_pos
  · exact ((((p.k_c.pow 2).div_const _).pow 2).add (c.pow 2)).sqrt
  intro t
  change √((p.k _^2/2)^2+p.v _^2)=√((p.k _^2/2)^2+p.v _^2)
  rw [p.k_step _,p.v_step _]

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.stress_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.max_exists
