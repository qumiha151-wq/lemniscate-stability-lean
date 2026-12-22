import Migration.Carrier.Macro.ApproximationMatrix

/-! # Pull a continuous obstruction back to its coefficient family -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {T : Slot → Slot → E →L[ℂ] F} {P : DataSum E →L[ℂ] DataSum F}
  {R : ℝ} {p q : ℕ}

def forms (W : DataSum E →L[ℂ] ℂ) (i : Slot) := W.comp (put i)

theorem forms_bound (W : DataSum E →L[ℂ] ℂ) (i : Slot) : ‖forms W i‖ ≤ ‖W‖ := by
  apply (forms W i).opNorm_le_bound (norm_nonneg W)
  intro x
  have r := W.le_opNorm (put i x)
  rwa [put_norm] at r

theorem forms_ext (W : DataSum E →L[ℂ] ℂ) (h : forms W = 0) : W = 0 := by
  apply by_columns
  intro i x
  exact DFunLike.congr_fun (congrFun h i) x

theorem forms_decay {T : Slot → Slot → E →L[ℂ] E} {K : DataSum E →L[ℂ] DataSum E}
    (e : Assembles K T) (u : EntryBound 1 0 T)
    (W : DataSum E →L[ℂ] ℂ) (h : ∀ y, W (y - K y) = 0) :
    Decays (fun i => ‖forms W i‖) := by
  refine dual_gain (fun i j x => -(T i j x)) u
    (fun i j x => (norm_neg _).le.trans ((T i j).le_opNorm x))
    (norm_nonneg W) (forms_bound W) ?_
  intro j x
  have v : W (K (put j x)) = W (put j x) := by
    have d := h (put j x)
    rw [map_sub,sub_eq_zero] at d
    exact d.symm
  have z := (map_columns W (K (put j x))).neg
  rw [v] at z
  apply z.congr_fun
  intro i
  rw [map_neg,e i j x]
  rfl

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.forms_decay
#print axioms MigrationGeometry.Carrier.Macro.forms_ext
