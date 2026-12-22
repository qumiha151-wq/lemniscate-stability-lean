import Migration.Carrier.Macro.ContinuousInverse

/-! # Change the time norm or remove the stored polynomial weights coefficient by coefficient -/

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

def Lifts (p : ℕ) (V : E →L[ℂ] F) (B : DataSum E →L[ℂ] DataSum F) :=
  ∀ x i, get i (B x) = V (raw p i x)

theorem lift_exists [CompleteSpace F] (p : ℕ) (V : E →L[ℂ] F) :
    ∃ B, Lifts p V B := by
  let T : Slot → E →L[ℂ] DataSum F :=
    fun i => (power p i)⁻¹ • (put i).comp V
  have h (i x) : ‖T i x‖ ≤ ‖V‖ * ‖x‖ := by
    unfold T
    rw [smul_apply,ContinuousLinearMap.comp_apply,norm_smul,norm_inv,power_norm,put_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (size_one i)))).trans (V.le_opNorm x)
  obtain ⟨B,s⟩ := extend_cols h
  refine ⟨B,fun x i => ?_⟩
  apply ((get i).hasSum (map_columns B x)).unique
  apply (hasSum_ite_eq i (V (raw p i x))).congr_fun
  intro j
  rw [s]
  unfold T
  rw [smul_apply,ContinuousLinearMap.comp_apply,map_smul,get_put]
  by_cases z : j=i
  · simp [z,raw_get]
  simp [Ne.symm z,z]

theorem Lifts.plain {V : E →L[ℂ] F} {B : DataSum E →L[ℂ] DataSum F}
    (v : Lifts 0 V B) (x : DataSum E) (i : Slot) : get i (B x) = V (get i x) := by
  rw [v,raw_zero]

theorem Lifts.raw_map {V : E →L[ℂ] F} {B : DataSum E →L[ℂ] DataSum F}
    (v : Lifts 0 V B) (p : ℕ) (x : DataSum E) (i : Slot) :
    raw p i (B x) = V (raw p i x) := by
  rw [raw_get,raw_get,v.plain,map_smul]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.lift_exists
#print axioms MigrationGeometry.Carrier.Macro.Lifts.raw_map
