import SolitonClassification.Limits.QuarterDrift

/-! # Convert the quarter-turn residual to the full angle coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def quarterMass (t : ℝ) := π*(1+t^2)/(4*omega0)

theorem quarterMass_pos (t : ℝ) : 0<quarterMass t := by
  have := omega0_pos
  unfold quarterMass;positivity

theorem angular_drift {t : ℝ} (u : t∈Ioo (0:ℝ) 1) :
    defect t/(π*(3*γ*(1-t^2)))=Q (ellipseVariable t)/(4*omega0*D*t^2) := by
  have a := u.1
  have j := omega0_pos
  have k := D_pos
  have b := sub_pos.mpr (pow_lt_one₀ u.1.le u.2 (by decide : (2:ℕ)≠0))
  rw [defect_eq a,amplitude,←D_sq]
  field_simp
  ring

theorem angle_coefficient {t : ℝ} (u : t∈Ioo (0:ℝ) 1) :
    (2*quarterMass t/period)^2*(defect t/(π*(3*γ*(1-t^2))))=angle t := by
  rw [angular_drift u,angle,K_eq,ellipseVariable,quarterMass]
  have i := u.1
  have j := omega0_pos
  have k := D_pos
  have p := period_pos
  field_simp
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.angular_drift
#print axioms ClosedSimilarity.Limits.Selected.angle_coefficient
