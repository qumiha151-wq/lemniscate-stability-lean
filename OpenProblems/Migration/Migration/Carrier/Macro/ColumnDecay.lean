import Migration.Carrier.Macro.AdjointDecay

/-! # Decay survives the dual column and the representing kernel -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 55000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {p q k : ℕ} {Z : Slot → Slot → ℝ}

variable {R C : ℝ} {u v : Slot → ℝ}

variable {a b : ℝ} {A : Slot → Slot → Paths a b}
    {W S : Slot → Form a b} {w : Slot → Paths a b}

def Coefficients (A : Slot → Slot → Paths a b) :=
  MatrixBound 0 2 (fun i j => ‖A i j‖)

theorem Decays.scale (s : Decays u) (r : 0 ≤ R) (l : ∀ j, v j ≤ R*u j) : Decays v := by
  intro k
  obtain ⟨C,p,w⟩ := s k
  refine ⟨R*C,mul_nonneg r p,fun j => ?_⟩
  apply (mul_le_mul_of_nonneg_left (l j) (pow_nonneg (size_pos _).le _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w j) r

theorem form_series_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Slot → E →L[ℂ] ℂ) (s : Summable fun i => ‖P i‖) (u : Slot → ℝ)
    (b : ∀ i, ‖P i‖ ≤ u i) (r : Summable u) : ‖∑' i, P i‖ ≤ ∑' i, u i :=
  (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum b r)

theorem column_decay (h : Coefficients A) (s : Decays fun i => ‖W i‖) :
    Enough A W ∧ Decays (fun j => ‖column A W j‖) := by
  have u : Enough A W :=
    (s.transpose (fun i => norm_nonneg (W i)) h (v:=fun _ => 0)
      (fun j _ => tsum_nonneg fun i => mul_nonneg (norm_nonneg (W i)) (norm_nonneg _))).1
  refine s.transpose (fun i => norm_nonneg (W i)) h (fun j r => ?_)
  exact form_series_bound (fun i => productForm (W i) (A i j)) (u.series j)
    (fun i => ‖W i‖*‖A i j‖) (fun i => productForm_bound (W i) (A i j)) r

theorem profile_decay (l : a ≤ b) (h : Coefficients A) (s : Decays fun i => ‖S i‖) :
    Enough A S ∧ Decays (fun j => ‖profile l A S j‖) := by
  have r := s.transpose (fun i => norm_nonneg (S i)) h
    (v:=fun j => ∑' i, ‖S i‖*‖A i j‖) (fun _ _ => le_rfl)
  exact ⟨r.1,r.2.scale (sub_nonneg.mpr l) (fun j => profile_bound r.1 j)⟩

theorem adj_decay (h : Coefficients A) (s : Decays fun i => ‖w i‖) :
    (∀ j, Summable fun i => ‖w i‖*‖A i j‖) ∧ Decays (fun j => ‖adj A w j‖) := by
  refine s.transpose (fun _ => norm_nonneg _) h ?_
  intro j r
  have y (i : Slot) : ‖A i j * w i‖ ≤ ‖w i‖*‖A i j‖ := by
    rw [mul_comm ‖w i‖]
    exact norm_mul_le ..
  have e := r.of_nonneg_of_le (fun _ => norm_nonneg _) y
  exact (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum y r)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.column_decay
#print axioms MigrationGeometry.Carrier.Macro.profile_decay
#print axioms MigrationGeometry.Carrier.Macro.adj_decay
