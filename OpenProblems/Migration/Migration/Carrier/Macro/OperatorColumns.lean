import Migration.Carrier.Macro.AbsoluteExtension

/-! # Absolute operator convergence in one column and a uniform tail criterion -/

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

def Assembles (P : DataSum E →L[ℂ] DataSum F) (T : Slot → Slot → E →L[ℂ] F) : Prop :=
  ∀ i j x, get i (P (put j x)) = T i j x

theorem Assembles.row (e : Assembles P T) (x : DataSum E) (i : Slot) :
    HasSum (fun j => T i j (get j x)) (get i (P x)) :=
  ((get i).hasSum (map_columns P x)).congr_fun fun j => (e i j _).symm

theorem Assembles.ext {Q : DataSum E →L[ℂ] DataSum F} (e : Assembles P T)
    (h : Assembles Q T) : P = Q :=
  by_columns fun j x => data_ext fun i => (e i j x).trans (h i j x).symm

def lifted (T : Slot → Slot → E →L[ℂ] F) (j i : Slot) : E →L[ℂ] DataSum F :=
  (put i).comp (T i j)

theorem lifted_norm (i j : Slot) : ‖lifted T j i‖ ≤ ‖T i j‖ := by
  apply (lifted T j i).opNorm_le_bound (norm_nonneg (T i j))
  intro x
  rw [lifted,ContinuousLinearMap.comp_apply,put_norm]
  exact (T i j).le_opNorm x

variable [CompleteSpace F]

theorem lifted_series {j : Slot} (s : Summable (fun i => ‖T i j‖)) :
    Summable (lifted T j) :=
  (s.of_nonneg_of_le (fun i => norm_nonneg (lifted T j i))
    (fun i => lifted_norm i j)).of_norm

theorem lifted_apply {j : Slot} (s : Summable (fun i => ‖T i j‖)) (x : E) (i : Slot) :
    get i ((∑' r, lifted T j r) x) = T i j x := by
  have h := (get i).hasSum ((ContinuousLinearMap.apply ℂ (DataSum F) x).hasSum
    (lifted_series s).hasSum)
  apply h.unique
  apply (hasSum_ite_eq i (T i j x)).congr_fun
  intro n
  change get i (put n (T n j x)) = _
  rw [get_put]
  by_cases r : i=n
  · simp [r]
  simp [r,Ne.symm r]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Assembles.row
#print axioms MigrationGeometry.Carrier.Macro.lifted_apply
