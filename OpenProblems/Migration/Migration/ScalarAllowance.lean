import Migration.ScalarChain

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



namespace Panel
open Evolution

/-- The existing integer allocations leave room for a uniform increase
of one quarter in all the rms errors. -/
def allowance (j : ℕ) : ℝ := (5/4)*cost j

private def subtot : ℕ → ℕ
  | 0 => 0
  | n+1 => subtot n + units n

private theorem sum_units (n : ℕ) : ∑ j ∈ Finset.range n, units j = subtot n := by
  induction n with
  | zero => simp [subtot]
  | succ n ih => rw [Finset.sum_range_succ,ih,subtot]

theorem full_allowance :
    ∑ j ∈ Finset.range 454, allowance j = 495/100000000 := by
  have e : subtot 454 = 39600 := by decide +kernel
  unfold allowance cost
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,sum_units,e]
  norm_num

theorem with_allowance (P : Panel) (cap : P.Bending) {j : ℕ} (hj : j < 454)
    {E : ℝ} (growth : P.Growth E) (rate : E ≤ ceilingRate j)
    (src : P.integralMass ≤ (5/4)^2 * (period * load (453-j)^2)) :
    Segment (P.seen 0) (P.seen P.S) (allowance j) := by
  have pos : 0 ≤ allowance j := by unfold allowance cost; positivity
  apply P.rms cap growth pos
  have h : Real.exp E ≤ ((2:ℝ)^levels j)^2 := by
    rw [← Real.exp_log (by positivity : (0:ℝ)<2), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Real.exp_le_exp]
    push_cast
    refine rate.trans ?_
    unfold ceilingRate
    have hl : (693:ℝ)/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ 2 * Real.log 2 * (levels j : ℝ) := by gcongr
      _ = _ := by ring
  have q := src.trans (mul_le_mul_of_nonneg_left (load_physical hj) (sq_nonneg _))
  rw [← mul_pow] at q
  exact (mul_le_mul q h (Real.exp_pos _).le (sq_nonneg _)).trans_eq
    (by rw [← mul_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]; rfl)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.full_allowance
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.with_allowance
