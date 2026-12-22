import Migration.Carrier.Center.NarrowMap

/-! # Distribution of the phase error before and after the smoothed restriction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]
variable [CompleteSpace E]

theorem scale_jacobi (R : ℤ) (k : ℕ) (a : Mixed wt 0 wt j x) :
    Frozen.jacobi 0 ∘ scale (taper R k) x = scale (taper R k) (Frozen.jacobi 0 ∘ x) := by
  funext m l
  have v := (order_scale _ (taper_pos R k m).le (a.row m)).1
  apply (cell_row_sum v 0 l).unique
  apply ((cell_row_sum (a.row m) 0 l).const_smul (taper R k m:ℂ)).congr_fun
  intro i
  rw [Pi.smul_apply,smul_comm]

theorem narrow_difference (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt (j+4) x) :
    physical N (down N R k x) - down N R k (Frozen.jacobi 0 ∘ x) =
      fold N 0 (error N 0 (scale (taper R k) x)) := by
  have b := scaled s k a
  have p : |waveNo N 0| ≤ 1 := by simp [waveNo]
  have e := physical_difference s.period 0 b (jacobi_mixed p b)
  rw [show waveNo N 0 = 0 by simp [waveNo],scale_jacobi R k a] at e
  exact e

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.narrow_difference
#print axioms MigrationGeometry.Carrier.Center.scale_jacobi
