import SolitonClassification.Limits.SupportFlux

/-! # The exact second-order integral constraint over an integral half-turn -/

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

theorem cancellation {u : ℝ} (h : p.SupportLap u) {n : ℤ} (i : turn p u=n*π) :
    (∫ t in (0:ℝ)..u, main g t) = -(∫ t in (0:ℝ)..u, extra g t) := by
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => flux_d g t)
    (((main_cont g).add (extra_cont g)).intervalIntegrable (0:ℝ) u)
  rw [square_return g h i,sub_self] at z
  rw [←add_eq_zero_iff_eq_neg,←intervalIntegral.integral_add
    ((main_cont g).intervalIntegrable _ _) ((extra_cont g).intervalIntegrable _ _)]
  exact z

theorem pure_zero {u : ℝ} (h : p.SupportLap u) {n : ℤ} (i : turn p u=n*π) (z : p.b=0) :
    (∫ t in (0:ℝ)..u, main g t) = 0 := by
  have v : p.a=1 := le_antisymm p.a_le (by simpa only [z,abs_zero,add_zero] using p.lower_a)
  rw [cancellation g h i]
  simp [extra,Arc.forcing,Arc.errorRe,Arc.errorIm,Arc.change,ex,ey,z,v]

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.cancellation
#print axioms ClosedSimilarity.Limits.Selected.Physical.pure_zero
