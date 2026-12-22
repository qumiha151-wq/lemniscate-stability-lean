import Migration.Carrier.Macro.OrderCoordinates

/-! # Normalize a matrix on the two polynomially weighted coefficient spaces -/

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

def normalized (p q : ℕ) (T : Slot → Slot → E →L[ℂ] F) (i j : Slot) :=
  (power p i / power q j) • T i j

theorem normalized_norm (p q : ℕ) (i j : Slot) :
    ‖normalized p q T i j‖ = (size i^p * ‖T i j‖) / size j^q := by
  rw [normalized,norm_smul,norm_div,power_norm,power_norm,div_mul_eq_mul_div]

theorem EntryBound.normalize [CompleteSpace F] (u : EntryBound p q T) :
    ∃ P, Assembles P (normalized p q T) := by
  obtain ⟨R,_,v⟩ := MatrixBound.forward u 0
  simp only [zero_add] at v
  have e (j : Slot) : Summable (fun i => ‖normalized p q T i j‖) := by
    simp_rw [normalized_norm]
    exact (v.col j).div_const _
  refine assemble_sum e (R:=R) (fun j => ?_)
  simp_rw [normalized_norm]
  rw [tsum_div_const,div_le_iff₀ (pow_pos (size_pos j) _)]
  exact v.bound j

def Weighted (p q : ℕ) (P : DataSum E →L[ℂ] DataSum F)
    (T : Slot → Slot → E →L[ℂ] F) :=
  ∀ i j x, raw p i (P (encoded q j x)) = T i j x

theorem EntryBound.weighted [CompleteSpace F] (u : EntryBound p q T) :
    ∃ P, Weighted p q P T := by
  obtain ⟨P,e⟩ := u.normalize
  refine ⟨P,fun i j x => ?_⟩
  rw [raw_get,encoded,e i j _,normalized,smul_apply,map_smul,smul_smul (power p i / power q j),
    div_mul_cancel₀ _ (power_ne _ _),inv_smul_smul₀ (power_ne _ _)]

theorem Weighted.row (e : Weighted p q P T) (x : DataSum E) (i : Slot) :
    HasSum (fun j => T i j (raw q j x)) (raw p i (P x)) := by
  apply ((raw p i).hasSum (map_columns P x)).congr_fun
  intro j
  rw [← e i,encoded_raw]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.EntryBound.weighted
#print axioms MigrationGeometry.Carrier.Macro.Weighted.row
