import Migration.Carrier.LongPeriod.PhaseWeight

/-! # A global Lipschitz estimate with cubic growth for the translated Jacobi family -/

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

def diffTerm (ξ τ : ℝ) (f : ℤ → E) (i l : ℤ) :=
  (row (l+(ξ+τ)) (l-i) - row (l+ξ) (l-i)) • f i

theorem diff_series (s : OrderSum wt j f) (ξ τ : ℝ) (l : ℤ) :
    HasSum (fun i => diffTerm ξ τ f i l)
      (Frozen.jacobi (ξ+τ) f l - Frozen.jacobi ξ f l) := by
  have d := (cell_row_sum s (ξ+τ) l).sub (cell_row_sum s ξ l)
  apply ((Equiv.subLeft l).hasSum_iff.mpr d).congr_fun
  intro i
  simp only [Function.comp_apply,Equiv.subLeft_apply,sub_sub_cancel,diffTerm,sub_smul]

theorem diff_bound (p : |ξ| ≤ 1) (τ : ℝ) (s : OrderSum wt (j+3) f) :
    OrderSum wt j (Frozen.jacobi (ξ+τ) f - Frozen.jacobi ξ f) ∧
    orderNorm wt j (Frozen.jacobi (ξ+τ) f - Frozen.jacobi ξ f) ≤
      changeCost τ * mom shiftKernel j * orderNorm wt (j+3) f := by
  have a : Summable (fun i => wt i ^ j * (wt i ^ 3 * ‖f i‖)) := by
    simpa only [OrderSum,pow_add,mul_assoc] using s
  have d (i l) : ‖diffTerm ξ τ f i l‖ ≤
      changeCost τ * shiftKernel (l-i) * (wt i ^ 3 * ‖f i‖) := by
    have b := phase_weight p τ l (l-i)
    rw [sub_sub_cancel] at b
    rw [diffTerm,norm_smul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  obtain ⟨_,v,t⟩ := ((shift_major j).scale (change_nn τ)).transfer.apply
    (fun i => mul_nonneg (pow_pos (wt_pos i) _).le (norm_nonneg _)) a _ d
  have w : Frozen.jacobi (ξ+τ) f - Frozen.jacobi ξ f =
      fun l => ∑' i, diffTerm ξ τ f i l :=
    funext fun l => (diff_series s ξ τ l).tsum_eq.symm
  rw [w]
  rw [mom_scale] at t
  exact ⟨v,by simpa only [orderNorm,pow_add,mul_assoc] using t⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.diff_series
#print axioms MigrationGeometry.Carrier.LongPeriod.diff_bound
