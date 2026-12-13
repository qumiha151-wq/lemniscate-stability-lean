import Migration.LocalMean
import Migration.LocalGather
import Migration.LocalEstimate
import Migration.LocalVelocity

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


def sizeS (p : Series) := mass (gather p)

theorem real_bound (p : Series) {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    |realVal p y x| ≤ sizeS p :=
  (Complex.abs_re_le_norm _).trans (val_control p hy x)

def sqS (p : Series) := prodS p p

def coeffH (S : ℝ) (q : Series) :=
  let v := reS (dx q)
  let w := reS (dx (dx q))
  times (diffS (sqS w) (times (sqS (sqS v)) (1/2))) S

def velocityS (S : ℝ) (q : Series) :=
  diffS (prim (coeffH S q)) (times (prodS (reS (dx q)) (reS (dx (dx q)))) S)

theorem val_stress (S : ℝ) (q : Series) (y x : ℝ) :
    val (coeffH S q) y x =
      ((trialH S (realVal (dx q) y) (realVal (dx (dx q)) y) x:ℝ):ℂ) := by
  simp only [coeffH,sqS,val_times,val_diffS,val_prodS,val_reS,trialH,realVal]
  push_cast
  ring

theorem stress_eq (S : ℝ) (q : Series) (y : ℝ) :
    realVal (coeffH S q) y = trialH S (realVal (dx q) y) (realVal (dx (dx q)) y) := by
  funext x
  exact congrArg Complex.re (val_stress S q y x)

theorem velocity_eq (S : ℝ) (q : Series) (y x : ℝ) :
    realVal (velocityS S q) y x = realVal (prim (coeffH S q)) y x -
      S*(realVal (dx q) y x * realVal (dx (dx q)) y x) := by
  simp only [velocityS,realVal,val_diffS,val_times,val_prodS,val_reS,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]

theorem round_velocity {S : ℝ} {q V : Series}
    (e : sizeS (diffS (velocityS S q) V) ≤ tol) {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    |realVal (prim (coeffH S q)) y x -
      S*(realVal (dx q) y x * realVal (dx (dx q)) y x) - realVal V y x| ≤ tol := by
  rw [← velocity_eq]
  have d := (real_bound (diffS (velocityS S q) V) hy x).trans e
  simpa only [realVal,val_diffS,Complex.sub_re] using d

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.real_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_stress
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.stress_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.velocity_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.round_velocity
