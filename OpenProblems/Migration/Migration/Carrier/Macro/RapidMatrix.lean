import Migration.Carrier.Macro.TwinIndex

/-! # Off-diagonal decay and its two weighted column bounds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 68000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {p q k : ℕ} {Z : Slot → Slot → ℝ}

/-- An operator with gain p and cost q in powers of the input frequency. -/
structure MatrixBound (p q : ℕ) (Z : Slot → Slot → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ Z i j
  control : ∀ k, ∃ M, Majorant k M ∧
    ∀ i j, size j ^ p * Z i j ≤ M (i.2-j.2)*size j ^ q

variable {u : Slot → ℝ}

theorem slot_column (v : ∀ i, 0 ≤ u i) (j : Slot) {M : ℤ → ℝ} (s : Majorant k M)
    {B : ℝ} (r : ∀ i, u i ≤ wt (i.2-j.2)^k * M (i.2-j.2) * B) :
    Summable u ∧ (∑' i, u i) ≤ 2*mom M k*B := by
  have h := (slot_weight s j).mul_right B
  have n := h.summable.of_nonneg_of_le v r
  exact ⟨n,hasSum_le r n.hasSum h⟩

theorem MatrixBound.forward (h : MatrixBound p q Z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Transfer (fun i => size i ^ (k+q))
      (fun i => size i ^ (k+p)) (fun j i => Z i j) C := by
  obtain ⟨M,s,y⟩ := h.control (k+p)
  have w (j : Slot) : Summable (fun i => size i^(k+p)*Z i j) ∧
      (∑' i, size i^(k+p)*Z i j) ≤ 2*mom M (k+p)*size j^(k+q) := by
    refine slot_column (fun i => mul_nonneg (pow_nonneg (size_pos _).le _) (h.nn i j))
      j s ?_
    intro i
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (size_pos _).le (slots_forward i j) (k+p)) (h.nn i j)).trans
    rw [mul_pow, pow_add (size j) k p,pow_add (size j) k q]
    have z := mul_le_mul_of_nonneg_left (y i j)
      (mul_nonneg (pow_nonneg (wt_pos (i.2-j.2)).le (k+p))
        (pow_nonneg (size_pos j).le k))
    linarith only [z]
  exact ⟨2*mom M (k+p),mul_nonneg (by norm_num) s.nonneg,fun j i => h.nn i j,
    fun _ => one_le_pow₀ (size_one _), fun j => (w j).1,fun j => (w j).2⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.MatrixBound.forward
