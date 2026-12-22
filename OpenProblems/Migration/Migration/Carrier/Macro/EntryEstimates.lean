import Migration.Carrier.Macro.DiffusionEntry

/-! # Bounded operator columns and absolutely convergent entry sums -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {a b d : ℝ} {p q : ℕ}

def EntryBound (p q : ℕ) (T : Slot → Slot → E →L[ℂ] F) :=
  MatrixBound p q (fun i j => ‖T i j‖)

theorem entry_bound (T : Slot → Slot → E →L[ℂ] F)
    (u : ∀ k, ∃ M, Majorant k M ∧ ∀ i j x,
      size j ^ p * ‖T i j x‖ ≤ M (i.2-j.2)*size j ^ q * ‖x‖) :
    EntryBound p q T := by
  refine ⟨fun i j => norm_nonneg (T i j),fun k => ?_⟩
  obtain ⟨M,s,r⟩ := u k
  refine ⟨M,s,fun i j => ?_⟩
  have y := pow_pos (size_pos j) p
  rw [mul_comm,← le_div_iff₀ y]
  apply (T i j).opNorm_le_bound
    (div_nonneg (mul_nonneg (s.nn _) (pow_nonneg (size_pos _).le _)) y.le)
  intro x
  rw [div_mul_eq_mul_div,le_div_iff₀ y,mul_comm]
  exact r i j x

theorem entry_sum [CompleteSpace F] {T : ℤ → E →L[ℂ] F} {M : ℤ → ℝ} (p : ∀ n, 0 ≤ M n)
    (s : Summable M) (r : ∀ n x, ‖T n x‖ ≤ M n*‖x‖) (x : E) :
    HasSum (fun n => T n x) ((∑' n, T n) x) := by
  have u : Summable (fun n => ‖T n‖) :=
    s.of_nonneg_of_le (fun i => norm_nonneg (T i)) (fun n => (T n).opNorm_le_bound (p n) (r n))
  exact (ContinuousLinearMap.apply ℂ F x).hasSum u.of_norm.hasSum

def scaled (S : Scale a b E) (P : Slot → Slot → Data a b →L[ℂ] Paths a b)
    (i j : Slot) := S.out.comp ((P i j).comp S.into)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.entry_bound
#print axioms MigrationGeometry.Carrier.Macro.entry_sum
