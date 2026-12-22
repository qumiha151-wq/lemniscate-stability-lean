import Migration.Carrier.Macro.OperatorColumns

/-! # Assemble a bounded matrix directly in the coefficient norm -/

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

theorem assemble_sum [CompleteSpace F]
    (s : ∀ j, Summable (fun i => ‖T i j‖))
    (b : ∀ j, (∑' i, ‖T i j‖) ≤ R) :
    ∃ P, Assembles P T := by
  have v (j : Slot) : ‖∑' i, lifted T j i‖ ≤ R := by
    have u := (s j).of_nonneg_of_le (fun i => norm_nonneg (lifted T j i))
      (fun i => lifted_norm (T:=T) i j)
    exact (norm_tsum_le_tsum_norm u).trans
      ((u.tsum_le_tsum (fun i => lifted_norm i j) (s j)).trans (b j))
  obtain ⟨P,h⟩ := extend_cols (T:=fun j => ∑' i, lifted T j i) (R:=R)
    (fun j x => ((∑' i, lifted T j i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (v j) (norm_nonneg _)))
  refine ⟨P,fun i j x => ?_⟩
  rw [h]
  exact lifted_apply (s j) x i

theorem EntryBound.columns (u : EntryBound p q T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j, Summable (fun i => ‖T i j‖) ∧
      size j^p * (∑' i, ‖T i j‖) ≤ R*size j^q := by
  obtain ⟨M,s,w⟩ := MatrixBound.control u 0
  refine ⟨2*mom M 0,mul_nonneg (by norm_num) s.nonneg,fun j => ?_⟩
  have r := slot_column (u:=fun i => size j^p*‖T i j‖)
    (fun i => mul_nonneg (pow_nonneg (size_pos _).le _) (norm_nonneg (T i j)))
    j s (B:=size j^q) (fun i => by simpa only [pow_zero,one_mul] using w i j)
  rw [tsum_mul_left] at r
  exact ⟨(summable_mul_left_iff (pow_pos (size_pos j) p).ne').mp r.1,r.2⟩

theorem EntryBound.assemble [CompleteSpace F] (u : EntryBound p 0 T) :
    ∃ P, Assembles P T := by
  obtain ⟨R,_,h⟩ := u.columns
  refine assemble_sum (fun j => (h j).1) (R:=R) fun j => ?_
  have t := (h j).2
  rw [pow_zero,mul_one] at t
  exact (le_mul_of_one_le_left (tsum_nonneg fun i => norm_nonneg (T i j))
    (one_le_pow₀ (size_one j))).trans t

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.EntryBound.assemble
