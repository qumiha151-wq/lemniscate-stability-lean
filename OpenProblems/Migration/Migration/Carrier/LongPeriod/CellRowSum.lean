import Migration.Carrier.LongPeriod.PhysicalRow

/-! # The cell row converges absolutely at arbitrary phase on summable data -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {z w ξ τ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℤ → E}

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem abs_total {I : Type*} {w : I → ℝ} {y : I → E}
    (u : ∀ i, 1 ≤ w i) (s : OrderSum w j y) :
    Summable (fun i => ‖y i‖) := by
  simpa only [OrderSum,pow_zero,one_mul] using (order_lower u (Nat.zero_le j) s).1

omit [CompleteSpace E] in
theorem scalar_array (a : ℤ → ℂ) (p : Summable (fun i => ‖a i‖))
    (y : ℤ → E) (q : Summable (fun i => ‖y i‖)) :
    Summable (fun i => ‖a i • y i‖) := by
  apply (p.mul_right (∑' i, ‖y i‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (q.le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem cell_row_sum (s : OrderSum wt j f) (ξ : ℝ) (l : ℤ) :
    HasSum (fun t => row (l+ξ) t • f (l-t)) (Frozen.jacobi ξ f l) := by
  have a : HasSum (fun t => (if t = (0:ℤ) then Frozen.diagonal ξ l else 0) • f (l-t))
      (Frozen.diagonal ξ l • f l) := by
    apply (hasSum_ite_eq (0:ℤ) _).congr_fun
    intro t
    split
    · subst t; simp
    exact zero_smul ..
  have b := (scalar_array _ (Frozen.term_sum ξ l) (fun t => f (l-t))
    ((Equiv.subLeft l).summable_iff.mpr (order_total s))).of_norm.hasSum
  apply (a.add b).congr_fun
  intro t
  rw [row_cell,add_smul]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.cell_row_sum
#print axioms MigrationGeometry.Carrier.LongPeriod.scalar_array
