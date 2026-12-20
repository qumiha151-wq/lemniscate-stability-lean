import SolitonClassification.Limits.ForceErrors

/-! # The second-order identity for actual periodic supports -/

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

theorem twist_cont (g : p.slow.Chart) : Continuous p.slow.twist := by
  have v : Continuous p.slow.cosine :=
    continuous_iff_continuousAt.mpr fun t => (p.slow.cosine_d (g.live t)).continuousAt
  exact (v.mul p.slow.F_c).div p.slow.w_c fun t => (g.live t).ne'

theorem follows (t : ℝ) :
    (arc g).Follows p.H⁻¹ t (speed p true t) (ex p t) (ey p t) := by
  refine ⟨g.live _,inv_pos.mpr p.Hp,?_,?_,?_,?_,?_⟩
  · rw [X_rule];exact (X_d g true t).deriv
  · rw [Y_rule];exact (Y_d g true t).deriv
  · rw [at_W];exact (stress_d g true t).deriv
  · exact (Exponential.Orbit.angle_d g true t).deriv.congr_deriv (phase g t)
  exact (cumulative_d (twist_cont g) t).congr_deriv (twist g t)

theorem corrected_d (t : ℝ) :
    HasDerivAt ((arc g).argument p.H⁻¹)
      ((speed p true t:ℂ)*((((p.H⁻¹)^2/p.slow.w t:ℝ):ℂ)*(arc g).remainder t+
        (arc g).forcing p.H⁻¹ (ex p t) (ey p t) t)) t :=
  (arc g).identity (follows g t)

theorem pure_d (z : p.b=0) (t : ℝ) :
    HasDerivAt ((arc g).argument p.H⁻¹)
      (((speed p true t*(p.H⁻¹)^2/p.slow.w t:ℝ):ℂ)*(arc g).remainder t) t := by
  have v : p.a=1 := le_antisymm p.a_le (by simpa only [z,abs_zero,add_zero] using p.lower_a)
  apply (arc g).unforced (follows g t) <;> simp [ex,ey,v,z]

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.follows
#print axioms ClosedSimilarity.Limits.Selected.Physical.corrected_d
#print axioms ClosedSimilarity.Limits.Selected.Physical.pure_d
