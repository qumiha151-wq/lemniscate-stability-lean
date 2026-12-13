import Mathlib.Analysis.Complex.ExponentialBounds
import Migration.LabelRms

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

/-- Panels are indexed backwards, from the terminal reference to the given initial data. -/
def levels (j : ℕ) : ℕ :=
  if j < 320 then 24 else if j < 336 then 29 else if j < 352 then 31 else 32

def units (j : ℕ) : ℕ :=
  if j < 320 then 12 else if j < 336 then 300 else if j < 368 then 700
  else if j < 384 then 250 else if j < 400 then 150 else 40

def cost (j : ℕ) : ℝ := (units j : ℝ)/10^10

def ceilingRate (j : ℕ) : ℝ := 2 * (693/1000) * levels j

private def tally : ℕ → ℕ
  | 0 => 0
  | n+1 => tally n + units n

private theorem tally_sum (n : ℕ) : ∑ j ∈ Finset.range n, units j = tally n := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [Finset.sum_range_succ,ih,tally]

theorem total_cost : ∑ j ∈ Finset.range 454, cost j ≤ 1/200000 := by
  have h : tally 454 = 39600 := by decide +kernel
  unfold cost
  rw [← Finset.sum_div,← Nat.cast_sum,tally_sum,h]
  norm_num

theorem rms_scaled (P : Panel) (cap : P.Bending) {j : ℕ} {E : ℝ} (growth : P.Growth E)
    (rate : E ≤ ceilingRate j) (src : P.integralMass ≤ (cost j / 2^(levels j))^2) :
    Segment (P.seen 0) (P.seen P.S) (cost j) := by
  have pos : 0 ≤ cost j := by unfold cost; positivity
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
  exact (mul_le_mul src h (Real.exp_pos _).le (sq_nonneg _)).trans_eq
    (by rw [← mul_pow,div_mul_cancel₀ _ (by positivity)])

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.total_cost
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.rms_scaled
