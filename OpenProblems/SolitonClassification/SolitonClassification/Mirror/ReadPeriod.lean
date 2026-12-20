import SolitonClassification.Mirror.OscillatorIncrements

/-! # Curvature periods advance the physical phase by integral cycles -/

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

variable (p : Journey) {a : ℝ}

theorem oscillator_period (k : Function.Periodic p.k a) :
    Function.Periodic (M ∘ fun s => p.phaseAt s+crest) a ∧
    Function.Periodic (V ∘ fun s => p.phaseAt s+crest) a := by
  have e (t : ℝ) : p.amp (p.parameter (t+a))=p.amp (p.parameter t) := by
    apply (sq_eq_sq₀ (p.amp_pos _).le (p.amp_pos _).le).mp
    rw [p.amp_sq,p.amp_sq]
    exact congrArg (p.R^2 * ·) (p.k_period_w k t)
  constructor
  · intro t
    have w := k t
    simp only [Journey.k,Function.comp_apply,Journey.curvature,e,Journey.U0,U,at_scale,at_m] at w
    exact mul_left_cancel₀ (show (√2:ℝ)≠0 by positivity)
      (mul_left_cancel₀ (p.amp_pos _).ne' w)
  intro t
  have w := p.k_period_v k t
  simp only [Journey.v,Function.comp_apply,Journey.slope,e,Journey.v0,at_v] at w
  exact mul_left_cancel₀ (sq_pos_of_pos (p.amp_pos _)).ne' w

theorem phase_return (i : 0<a) (k : Function.Periodic p.k a) :
    ∃ m : ℕ, 0<m ∧ ∀ t, p.phaseAt (t+a)=p.phaseAt t+m*cycle := by
  obtain ⟨r,s⟩ := oscillator_period p k
  obtain ⟨m,b,q⟩ := cycle_shift i (p.phaseAt_c.add continuous_const)
    (fun _ _ w => add_lt_add_left (p.phaseAt_mono w) crest) r s
  refine ⟨m,b,fun t => ?_⟩
  have y := q t
  simp only [Pi.add_apply] at y
  linarith

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.phase_return
