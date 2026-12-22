import Migration.Carrier.Macro.DiffusionSystem

/-! # A single off-diagonal majorant for every component of the differential operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

theorem add_major {k : ℕ} {M N : ℤ → ℝ} (u : Majorant k M) (v : Majorant k N) :
    Majorant k (fun n => M n + N n) := by
  refine ⟨fun n => add_nonneg (u.nn n) (v.nn n),?_⟩
  simp only [mul_add]
  exact u.sum.add v.sum

theorem four_entries (F : Bool → Bool → Factor) (a b : ℝ) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ e f n, ‖(F e f).coef a b n‖ ≤ M n := by
  let g := fun i j => (F i j).moment a b k
  have h := add_major (add_major (g false false) (g false true))
    (add_major (g true false) (g true true))
  refine ⟨_,h,fun i j n => ?_⟩
  cases i <;> cases j <;> linarith only [(g false false).nn n,(g false true).nn n,
    (g true false).nn n,(g true true).nn n]

theorem Law.coefficients (D : Law a b d) : Coefficients D.matrix := by
  refine ⟨fun _ _ => norm_nonneg _,fun k => ?_⟩
  obtain ⟨X,u,x⟩ := four_entries D.leading a b k
  obtain ⟨Y,v,y⟩ := four_entries D.B a b k
  obtain ⟨Z,w,z⟩ := four_entries D.C a b k
  refine ⟨_,add_major (add_major u v) w,fun i j => ?_⟩
  rw [pow_zero,one_mul,Law.matrix,add_mul,add_mul]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans ?_) ?_
  · rw [norm_smul,norm_smul,norm_pow,mul_comm (X _),mul_comm (Y _)]
    exact add_le_add
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (diff_bound _) _) (x _ _ _) (norm_nonneg _)
        (sq_nonneg _))
      (mul_le_mul ((diff_bound _).trans (le_self_pow₀ (size_one j) (by decide))) (y _ _ _)
        (norm_nonneg _) (sq_nonneg _))
  exact (z _ _ _).trans (le_mul_of_one_le_right (w.nn _) (one_le_pow₀ (size_one _)))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.coefficients
