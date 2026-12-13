import Migration.VariationReadout
import Migration.VariationLinear
import Migration.VariationShift
import Migration.ContinuationHorizon

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open AngleRecovery PhysicalModes AngularReality
set_option maxHeartbeats 800000

private def launchTime : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩

/-- Recover the real part of the angle at the spatial origin. The heat
extension is evaluated only at its initial time. -/
def readData : Data →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ launchTime).comp ((readPathL 1).comp (heatLinear 1))

theorem readData_norm (d : Data) : ‖readData d‖ ≤ ‖d‖ :=
  ((readPath (heat 1 d)).norm_coe_le_norm launchTime).trans
    ((readPath_norm _).trans (heat_norm 1 d))

private theorem heat_launch (d : Data) (n : ℤ) : heat 1 d n launchTime = d n := by
  change (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n = d n
  simp

theorem readData_dataAt {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) :
    readData (dataAt t x) = readPath x t := by
  change readPath (heat 1 (dataAt t x)) launchTime = readPath x t
  rw [readPath_apply,readPath_apply]
  apply congrArg Complex.re
  apply tsum_congr
  intro n
  change heat 1 (dataAt t x) n launchTime / ((1+(n:ℝ)^2 : ℝ):ℂ) * Field.wave n 0 =
    x n t / ((1+(n:ℝ)^2 : ℝ):ℂ) * Field.wave n 0
  rw [heat_launch,dataAt_apply]

theorem readData_phase (f : ℝ → ℝ) (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) (a : ℝ) :
    readData (shiftData a (realData f pf sf)) = f a := by
  have eq := Field.angle_of_weighted_coeff (heat 1 (realData f pf sf)) launchTime
    (fun s => (f s:ℂ)) (Complex.continuous_ofReal.comp sf.continuous)
    (fun s => congrArg Complex.ofReal (pf s)) (fun n =>
      (heat_launch _ n).trans (realData_apply f pf sf n))
  change readPath (heat 1 (shiftData a (realData f pf sf))) launchTime = _
  rw [readPath_apply,←shift_heat,reconstructedAngle_shift,zero_add,←eq]
  rfl

/-- The same observation applied at every time of a continuous data path. -/
def observe (H : ℝ) : C(Icc (0:ℝ) H, Data) →L[ℝ] C(Icc (0:ℝ) H, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) H) readData

theorem observe_apply (H : ℝ) (X : C(Icc (0:ℝ) H, Data)) (t : Icc (0:ℝ) H) :
    observe H X t = readData (X t) := rfl

theorem observe_norm (H : ℝ) (X : C(Icc (0:ℝ) H, Data)) : ‖observe H X‖ ≤ ‖X‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
    (readData_norm (X t)).trans (X.norm_coe_le_norm t)

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.readData_phase
#print axioms MigrationGeometry.RestartDuhamel.readData_dataAt
#print axioms MigrationGeometry.RestartDuhamel.observe_norm
