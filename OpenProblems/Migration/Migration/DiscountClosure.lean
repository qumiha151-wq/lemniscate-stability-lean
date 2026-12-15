import Migration.DiscountData

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel
namespace Reference
variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ}
  (h : Reference F k a) (e : Errors F k) {i : ℕ} {s : ℝ}
include h e

/-- The successive budgets telescope. There is no factor for the
number of pieces in the bound on loss of closure. -/
theorem chord (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    ‖(F i).weightedMean (input F i) s‖ ≤ 15 * credit (path F) k i := by
  have one (j : ℕ) (hj : j ≤ 453)
      (start : ‖(F j).weightedMean (input F j) (F j).S‖ ≤ 15 * credit (path F) k (j+1))
      (v : ℝ) (hv : v ∈ Icc 0 (F j).S) :
      ‖(F j).weightedMean (input F j) v‖ ≤ 15 * credit (path F) k j := by
    have d := (F j).weighted_bound (input F j) (h.qp j hj) (e.rms j hj)
      (fun _ hu => (h.radius j hj _ hu).2) hv
    linarith only [d,start,decrease (path F) k j]
  have start (j : ℕ) (hj : j ≤ 453) :
      ‖(F j).weightedMean (input F j) (F j).S‖ ≤ 15 * credit (path F) k (j+1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [weightedMean,h.initial_closed,mul_zero,norm_zero]
      exact mul_nonneg (by norm_num) (credit_pos ..).le
    | of_succ j hj ih =>
      have v := one (j+1) hj ih 0 ⟨le_rfl,(F _).size.le⟩
      have m : centreDir (F j).f (F j).S = centreDir (F (j+1)).f 0 := by
        simp only [centreDir,h.join j hj]
      rw [weightedMean,m,radius_end,input,right_step F 453 Seed.anchor hj]
      exact v
  exact one i hi (start i hi) s hs

theorem close (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    ‖centreDir (F i).f s‖ ≤ 3 * credit (path F) k (i+1) := by
  have d := h.chord e hi hs
  have r := (F i).radius_pos (input F i) s
  rw [weightedMean,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r] at d
  have y := mul_le_mul_of_nonneg_right (h.radius i hi s hs).1 (norm_nonneg (centreDir (F i).f s))
  linarith only [d,y,bounded_ratio (path F) k (h.cap i hi)]

theorem tiny (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    ‖centreDir (F i).f s‖ ≤ 1/10^18 := by
  linarith only [h.close e hi hs,upper (path F) k (i+1)]

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.chord
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.close
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.tiny
