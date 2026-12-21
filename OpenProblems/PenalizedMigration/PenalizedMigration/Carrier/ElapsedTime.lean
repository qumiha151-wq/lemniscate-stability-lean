import PenalizedMigration.Carrier.WindingPhysical

/-! # Integrate the fourth power of radius to compare every physical clock -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

def elapsed (R : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, R u ^ 4

@[simp] theorem elapsed_zero (R : ℝ → ℝ) : elapsed R 0 = 0 :=
  intervalIntegral.integral_same

namespace Family

variable (p : Family h m θ A M)
include p

theorem fourth (r : ℝ) :
    Regular h (fun z t => scaleR r (A z.1) (M z.1) t ^ 4) := by
  have k := (p.radius 0 r).regular
  have u := k.mul k
  simp only [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_two]
  exact u.mul u

theorem elapsed_cont (r a : ℝ) :
    ContinuousOn (elapsed (scaleR r (A a) (M a))) (Icc 0 h) :=
  (p.fourth r).primitiveT.continuous_time (a,0)

theorem elapsed_rate (r a : ℝ) {t : ℝ} (u : t ∈ Ioo 0 h) :
    HasDerivAt (elapsed (scaleR r (A a) (M a))) (scaleR r (A a) (M a) t ^ 4) t :=
  (p.fourth r).primitiveT_rate (a,0) t u

theorem elapsed_increasing {r : ℝ} (v : 0 < r) (a : ℝ) :
    StrictMonoOn (elapsed (scaleR r (A a) (M a))) (Icc 0 h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (p.elapsed_cont r a)
  rw [interior_Icc]
  intro t i
  rw [(p.elapsed_rate r a i).deriv]
  exact pow_pos (scale_pos v _ _ _) _

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.elapsed_rate
#print axioms MigrationGeometry.Carrier.Winding.Family.elapsed_increasing
