import Migration.Carrier.Macro.AbsoluteData

/-! # A uniformly bounded family of columns extends uniquely in the absolute norm -/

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

variable {T : Slot → E →L[ℂ] F} {R : ℝ}

theorem map_columns (P : DataSum E →L[ℂ] F) (x : DataSum E) :
    HasSum (fun i => P (put i (get i x))) (P x) :=
  P.hasSum (data_cols x)

theorem by_columns {P Q : DataSum E →L[ℂ] F}
    (h : ∀ i x, P (put i x) = Q (put i x)) : P=Q := by
  apply ContinuousLinearMap.ext
  intro x
  exact (map_columns P x).unique ((map_columns Q x).congr_fun fun i => h i _)

theorem column_norm_bound {P : DataSum E →L[ℂ] F} (r : 0 ≤ R)
    (h : ∀ i x, ‖P (put i x)‖ ≤ R*‖x‖) : ‖P‖ ≤ R := by
  apply P.opNorm_le_bound r
  intro x
  exact (map_columns P x).norm_le_of_bounded ((data_size x).mul_left R) (fun i => h i _)

variable [CompleteSpace F]

theorem extend_cols (h : ∀ i x, ‖T i x‖ ≤ R*‖x‖) :
    ∃ P : DataSum E →L[ℂ] F, ∀ i x, P (put i x) = T i x := by
  let S := fun i (x : DataSum E) => T i (get i x)
  have s (x : DataSum E) : Summable fun i => S i x :=
    Summable.of_norm_bounded ((data_size x).mul_left R).summable (fun i => h i _)
  let P : DataSum E →ₗ[ℂ] F :=
    { toFun := fun x => ∑' i, S i x
      map_add' := by
        intro x y
        rw [← (s x).tsum_add (s y)]
        simp only [S,map_add]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,← ((s x).hasSum.const_smul c).tsum_eq]
        simp only [S,map_smul] }
  have e (x) : ‖P x‖ ≤ R*‖x‖ :=
    (s x).hasSum.norm_le_of_bounded ((data_size x).mul_left R) (fun i => h i _)
  refine ⟨P.mkContinuous R e,fun i x => ?_⟩
  change (∑' j, S j (put i x)) = _
  simp only [S,get_put]
  rw [tsum_eq_single i]
  · simp
  intro j n
  simp [n]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.extend_cols
#print axioms MigrationGeometry.Carrier.Macro.column_norm_bound
