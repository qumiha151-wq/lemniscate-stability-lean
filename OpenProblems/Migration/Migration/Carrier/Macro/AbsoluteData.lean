import Migration.Carrier.Macro.KernelApproximation

/-! # The coefficient-sum Banach space and its coordinate columns -/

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

abbrev DataSum (E : Type*) [NormedAddCommGroup E] := lp (fun _ : Slot => E) 1

def put (i : Slot) : E →L[ℂ] DataSum E :=
  lp.singleContinuousLinearMap ℂ (fun _ : Slot => E) 1 i

def get (i : Slot) : DataSum E →L[ℂ] E := lp.evalCLM ℂ (fun _ : Slot => E) 1 i

theorem get_put (i j : Slot) (x : E) :
    get i (put j x) = if i=j then x else 0 := by
  change (lp.single (E:=fun _ : Slot => E) 1 j x : DataSum E) i = _
  rw [lp.single_apply]
  by_cases h : i=j
  · simp [h]
  simp [h]

theorem put_norm (i : Slot) (x : E) : ‖put i x‖ = ‖x‖ :=
  lp.norm_single (E:=fun _ : Slot => E) zero_lt_one i x

theorem data_cols (x : DataSum E) : HasSum (fun i => put i (get i x)) x :=
  lp.hasSum_single (by simp) x

theorem data_size (x : DataSum E) : HasSum (fun i => ‖get i x‖) ‖x‖ := by
  have h := (memℓp_gen_iff (p:=1) (by simp)).mp (lp.memℓp x)
  have v := lp.norm_eq_tsum_rpow (p:=1) (by simp) x
  simp only [ENNReal.toReal_one,one_div,inv_one,Real.rpow_one] at h v
  rw [v]
  exact h.hasSum

theorem data_ext {x y : DataSum E} (h : ∀ i, get i x = get i y) : x=y :=
  lp.ext (funext h)

theorem get_bound (i : Slot) (x : DataSum E) : ‖get i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm one_ne_zero x i

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.data_cols
#print axioms MigrationGeometry.Carrier.Macro.data_size
#print axioms MigrationGeometry.Carrier.Macro.data_ext
