import Migration.VariationReadout

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel

/-- A translated finite path extended by its two endpoint values. -/
def clampPath {H h : ℝ} (hh : 0 ≤ h) (v : ℝ) (X : C(Icc (0:ℝ) h, Data)) :
    C(Icc (0:ℝ) H, Data) :=
  X.comp ⟨fun t => projIcc 0 h hh ((t:ℝ)-v),
    continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)⟩

@[simp] theorem clampPath_apply {H h : ℝ} (hh : 0 ≤ h) (v : ℝ)
    (X : C(Icc (0:ℝ) h, Data)) (t : Icc (0:ℝ) H) :
    clampPath hh v X t = X (projIcc 0 h hh ((t:ℝ)-v)) := rfl

theorem clampPath_smooth (H : ℝ) {h : ℝ} (hh : 0 ≤ h) (v : ℝ) :
    ContDiff ℝ ∞ (clampPath (H:=H) hh v) := by
  let arg : C(Icc (0:ℝ) H, Icc (0:ℝ) h) := ⟨fun t => projIcc 0 h hh ((t:ℝ)-v),
    continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)⟩
  exact (ContinuousMap.compCLM ℝ Data arg).contDiff

def flatData (H : ℝ) (d : Data) : C(Icc (0:ℝ) H, Data) :=
  ContinuousMap.const _ d

@[simp] theorem flatData_apply (H : ℝ) (d : Data) (t : Icc (0:ℝ) H) :
    flatData H d t = d := rfl

theorem flatData_smooth (H : ℝ) : ContDiff ℝ ∞ (flatData H) :=
  (ContinuousLinearMap.const ℝ (Icc (0:ℝ) H) : Data →L[ℝ] C(Icc (0:ℝ) H, Data)).contDiff

theorem atTime_smooth {H : ℝ} (t : Icc (0:ℝ) H) :
    ContDiff ℝ ∞ (fun X : C(Icc (0:ℝ) H, Data) => X t) :=
  (ContinuousMap.evalCLM ℝ t : C(Icc (0:ℝ) H, Data) →L[ℝ] Data).contDiff

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.clampPath_smooth
#print axioms MigrationGeometry.RestartDuhamel.flatData_smooth
#print axioms MigrationGeometry.RestartDuhamel.atTime_smooth
