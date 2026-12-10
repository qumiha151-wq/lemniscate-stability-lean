import Migration.ClosedTimeProjected
import Migration.ReferenceGeometry

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial

/-- The reference launch on a genuinely one-sided smooth time interval.
The only prescribed data are the material flow, its period and its
actual initial position, given by the 500-mode closed reference. -/
theorem forward_reference {a b:ℝ} (D:OneSided.ClosedMaterial a b) (ab:a<b)
    (flow:D.Elastic) (per:D.period=PhysicalModes.period) (start:D.position a=curve) :
    Nonempty (OneSided.Realization D ab
      (fun x=>ProjectedAngle.corrected (-discarded) (initialAngle x+Real.pi))) :=
  (OneSided.of_reflected_primitive D ab flow
    ((raw_smooth referenceModes).differentiable (by simp))
    (by rw [per];exact raw_periodic referenceModes) discarded center start).2

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.forward_reference
