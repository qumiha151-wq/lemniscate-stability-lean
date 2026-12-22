import Migration.Carrier.Macro.LowerBlock

/-! # The principal coefficient of the adjoint has the opposite sign -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable {w : Slot → Paths a b} {e : Bool} {t : Icc a b}

variable {U : Bool → Field a b} {D : Law a b d}

def lower (D : Law a b d) (U : Bool → Field a b) (j e : Bool) (t x : ℝ) :=
  rest (D.leading e j) (D.B e j) (D.C e j) (U e) t x

theorem Tracks.error (r : Tracks D U w t) (j : Bool) (x : ℝ) :
    (U j).err (-sign j) (Function.curry D.c) t x =
    -(lower D U j false t x + lower D U j true t x) := by
  unfold Field.err Macro.error
  rw [r.equation]
  unfold term lower
  rw [block_eq,block_eq,D.leading_at,D.leading_at,Complex.real_smul]
  cases j <;> simp [Function.curry] <;> ring

def total (U : Bool → Field a b) (t x : ℝ) :=
  ‖(U false).u t x‖+‖(U false).x t x‖+‖(U true).u t x‖+‖(U true).x t x‖

theorem total_nn (U : Bool → Field a b) (t x : ℝ) : 0 ≤ total U t x := by
  unfold total
  positivity

theorem Law.error_bound (D : Law a b d) (j : Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Bool → Field a b} {w} {t : Icc a b},
      Tracks D U w t → ∀ x,
      ‖(U j).err (-sign j) (Function.curry D.c) t x‖ ≤ K * total U t x := by
  obtain ⟨X,h,y⟩ := rest_bound (D.leading false j) (D.B false j) (D.C false j) a b
  obtain ⟨Y,k,z⟩ := rest_bound (D.leading true j) (D.B true j) (D.C true j) a b
  refine ⟨X+Y,add_nonneg h k,fun {U w t} v x => ?_⟩
  rw [v.error,norm_neg,add_mul]
  apply (norm_add_le ..).trans
  unfold lower total
  rw [add_assoc (‖(U false).u t x‖+‖(U false).x t x‖)]
  exact add_le_add
    ((y _ _ t.property x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) h))
    ((z _ _ t.property x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) k))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.error_bound
