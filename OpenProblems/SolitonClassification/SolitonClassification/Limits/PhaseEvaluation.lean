import SolitonClassification.Limits.PhaseDifferentiation

/-! # Pointwise arithmetic in the periodic coefficient algebra -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem at_add (f g : Wave) (t : ℝ) :
    atPhase (f+g) t=atPhase f t+atPhase g t := rfl
theorem at_sub (f g : Wave) (t : ℝ) :
    atPhase (f-g) t=atPhase f t-atPhase g t := rfl
theorem at_mul (f g : Wave) (t : ℝ) :
    atPhase (f*g) t=atPhase f t*atPhase g t := rfl
theorem at_scale (s : ℝ) (f : Wave) (t : ℝ) :
    atPhase (s • f) t=s*atPhase f t := rfl
theorem at_pow (f : Wave) (n : ℕ) (t : ℝ) :
    atPhase (f^n) t=atPhase f t^n := rfl
theorem at_1 (t : ℝ) : atPhase 1 t=1 := rfl
theorem at_neg (f : Wave) (t : ℝ) : atPhase (-f) t= -atPhase f t := rfl

theorem fast_d (x y : ℝ) : Diff (fast x y) (W x y-B₁ x y) := by
  apply ((U_d.mul ((v_d.scale x).add (u_d.scale y))).scale (1/2:ℝ)).replace
  apply wave_ext
  intro t
  simp only [W,B₁,L,G,at_add,at_sub,at_mul,at_scale,at_pow,at_neg,at_1]
  linear_combination -(x/2)*oval_wave t + (-x*atPhase u t+y*atPhase vW t)/2*U_sq t

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.fast_d
