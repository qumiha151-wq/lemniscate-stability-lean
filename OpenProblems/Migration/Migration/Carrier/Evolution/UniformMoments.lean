import Migration.Carrier.Evolution.SmoothFamily

/-! # One summable Fourier majorant for all members of a compact parameter family -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
  {F : P × ℝ → ℂ}

theorem SmoothFamily.decay (h : SmoothFamily F) (c : IsCompact D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, ∀ n, wt n ^ k * ‖cf 0 (slice F p) n‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,b⟩ := (c.prod (isCompact_Icc (a := (0:ℝ)) (b := 2*π))).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun p hp n => ?_⟩
    rw [pow_zero,one_mul]
    exact (cf_bound (fun x hx => b (p,x) ⟨hp,hx⟩) 0 n).trans (le_max_right ..)
  | succ k ih =>
    obtain ⟨C,u,b⟩ := ih h
    obtain ⟨K,v,d⟩ := ih h.next
    refine ⟨C+K,add_pos u v,fun p hp n => ?_⟩
    rw [pow_succ,mul_assoc,weight_step (h.cyc p) (h.space p)
      (h.next.smooth_slice p).continuous,mul_add]
    exact add_le_add (b p hp n) (d p hp n)

theorem SmoothFamily.majorant (h : SmoothFamily F) (c : IsCompact D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, ∀ n,
      wt n ^ k * ‖cf 0 (slice F p) n‖ ≤ C * kernel n := by
  obtain ⟨C,w,d⟩ := h.decay c (k+2)
  refine ⟨C,w,fun p hp n => ?_⟩
  rw [kernel,← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos (wt_pos _)),mul_right_comm,← pow_add]
  exact d p hp n

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.SmoothFamily.decay
#print axioms MigrationGeometry.Carrier.Evolution.SmoothFamily.majorant
