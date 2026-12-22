import Migration.Carrier.Macro.BackColumn

/-! # Repeated decay improvement and absolute Fourier moments -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {p q k : ℕ} {Z : Slot → Slot → ℝ}

variable {R C : ℝ} {u v : Slot → ℝ}

def Decays (u : Slot → ℝ) := ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, size i^k * u i ≤ C

theorem Decays.sum (s : Decays u) (n : ∀ i, 0 ≤ u i) (k : ℕ) :
    Summable fun i => size i ^ k * u i := by
  obtain ⟨C,_,e⟩ := s (k+2)
  refine (size_sum.mul_right C).of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (size_pos _).le _) (n _)) fun i => ?_
  have z := e i
  rw [pow_add,mul_right_comm] at z
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos (size_pos i) _)]
  exact z

theorem Decays.transpose (s : Decays u) (n : ∀ i, 0 ≤ u i) (h : MatrixBound p q Z)
    (l : ∀ j, Summable (fun i => u i*Z i j) → v j ≤ ∑' i, u i*Z i j) :
    (∀ j, Summable (fun i => u i*Z i j)) ∧ Decays v := by
  have b (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, Summable (fun i => u i*Z i j) ∧
      size j^(k+p)*(∑' i, u i*Z i j) ≤ C := by
    obtain ⟨_,r,e⟩ := s (k+q)
    exact h.back n r e
  obtain ⟨_,_,x⟩ := b 0
  refine ⟨fun j => (x j).1,fun k => ?_⟩
  obtain ⟨C,r,e⟩ := b k
  refine ⟨C,r,fun j => ?_⟩
  apply (mul_le_mul_of_nonneg_left (l j (e j).1) (pow_nonneg (size_pos _).le _)).trans
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (size_one j) (Nat.le_add_right k p))
    (tsum_nonneg fun i => mul_nonneg (n i) (h.nn i j))).trans (e j).2

theorem iterate (h : MatrixBound 1 0 Z) (n : ∀ i, 0 ≤ u i)
    (r : 0 ≤ C) (b : ∀ i, u i ≤ C)
    (l : ∀ j, Summable (fun i => u i*Z i j) → u j ≤ ∑' i, u i*Z i j) :
    Decays u := by
  intro k
  induction k with
  | zero => exact ⟨C,r,fun i => by simpa using b i⟩
  | succ k ih =>
    obtain ⟨R,v,w⟩ := ih
    obtain ⟨D,o,z⟩ := h.back (k:=k) n v w
    exact ⟨D,o,fun j => (mul_le_mul_of_nonneg_left (l j (z j).1)
      (pow_nonneg (size_pos _).le _)).trans (z j).2⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Decays.sum
#print axioms MigrationGeometry.Carrier.Macro.Decays.transpose
#print axioms MigrationGeometry.Carrier.Macro.iterate
