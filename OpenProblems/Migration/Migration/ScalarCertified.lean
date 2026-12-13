import Migration.ScalarCheck
import Migration.ScalarOrder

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


open ExactInitial.Packed
namespace Moments

set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem ok1 : check model1 = true := by decide +kernel
private theorem ok2 : check model2 = true := by decide +kernel
private theorem ok3 : check model3 = true := by decide +kernel
private theorem ok4 : check model4 = true := by decide +kernel
private theorem ok5 : check model5 = true := by decide +kernel
private theorem ok6 : check model6 = true := by decide +kernel
private theorem ok7 : check model7 = true := by decide +kernel

theorem all_models : models.all check = true := by
  simp only [models,List.all_cons,first_model,ok1,ok2,ok3,ok4,ok5,ok6,ok7,List.all_nil,
    Bool.and_self]

/-- A whole-period bound, proved directly for every one of the eight
templates. No supplied numerical moment is used. -/
theorem model_mean (i : ℕ) (hi : i < 8) :
    ‖meanX (fun x => direction (template (model i) x))‖ ≤ 1/15 := by
  have hl : i < models.length := by rw [models_length]; exact hi
  have mem : model i ∈ models := by
    rw [model,List.getElem?_eq_getElem hl,Option.getD_some]
    exact List.getElem_mem hl
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_models _ mem)
  exact bound (template_cont _) (sample _) (moment _ (model_real i hi) h.1)
    (of_decide_eq_true h.2)

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.all_models
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.model_mean
