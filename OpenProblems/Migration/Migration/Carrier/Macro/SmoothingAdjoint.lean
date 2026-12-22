import Migration.Carrier.Macro.ColumnDecay

/-! # Annihilation of a parametrix gains all powers on the dual side -/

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

variable {a b : ℝ} {A : Slot → Slot → Paths a b}
    {W S : Slot → Form a b} {w : Slot → Paths a b}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem dual_gain {W : Slot → E →L[ℂ] ℂ} (K : Slot → Slot → E → E)
    (h : MatrixBound 1 0 Z) (k0 : ∀ i j x, ‖K i j x‖ ≤ Z i j * ‖x‖)
    (r : 0 ≤ C) (v : ∀ i, ‖W i‖ ≤ C)
    (e : ∀ j x, HasSum (fun i => W i (K i j x)) (-(W j x))) :
    Decays (fun i => ‖W i‖) := by
  apply iterate h (fun i => norm_nonneg (W i)) r v
  intro j s
  apply (W j).opNorm_le_bound (tsum_nonneg fun i => mul_nonneg (norm_nonneg (W i)) (h.nn i j))
  intro x
  have b (i) : ‖W i (K i j x)‖ ≤ ‖W i‖*Z i j*‖x‖ := by
    rw [mul_assoc]
    exact ((W i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (k0 i j x) (norm_nonneg (W i)))
  have z := s.mul_right ‖x‖
  have u := z.of_nonneg_of_le (fun _ => norm_nonneg _) b
  have y := (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum b z)
  rwa [(e j x).tsum_eq,norm_neg,tsum_mul_right] at y

def Spatial (w : Slot → Paths a b) :=
  ∀ k, OrderSum size k w

theorem regular_adjoint (l : a < b) (e : Erases l.le A W) (c : Coefficients A)
    (s : Decays fun i => ‖W i‖) :
    ∃ w, Represents l.le W w ∧ Terminal l.le A w ∧ Spatial w ∧ Spatial (adj A w) := by
  obtain ⟨x,q⟩ := column_decay c s
  obtain ⟨y,t⟩ := profile_decay l.le c q
  obtain ⟨z,v⟩ := adj_decay c t
  obtain ⟨m,n⟩ := e.classical l x y z
  exact ⟨_,m,n,t.sum (fun _ => norm_nonneg _),v.sum (fun _ => norm_nonneg _)⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.dual_gain
#print axioms MigrationGeometry.Carrier.Macro.regular_adjoint
