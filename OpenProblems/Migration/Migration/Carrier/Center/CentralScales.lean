import Migration.Carrier.Center.CentralNorm

/-! # Choose the central smoothing scale after fixing the central width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}

structure Scales (N R : ℤ) (η : ℝ) : Prop where
  period : 0 < N
  radius : 0 < R
  positive : 0 < η
  small : η ≤ 1/2
  floor : R = ⌊η*(N:ℝ)⌋
  inv : (R:ℝ)⁻¹ ≤ η

theorem scales_eventually (v : 0 < η) (u : η ≤ 1/2) :
    ∀ᶠ N : ℤ in atTop, Scales N ⌊η*(N:ℝ)⌋ η := by
  obtain ⟨n,a⟩ := exists_int_gt ((η⁻¹+1)/η)
  filter_upwards [eventually_ge_atTop n] with N b
  have z := (div_lt_iff₀ v).mp (a.trans_le (show (n:ℝ) ≤ N by exact_mod_cast b))
  rw [mul_comm] at z
  have w : (0:ℝ) < N := pos_of_mul_pos_right (lt_trans (by positivity) z) v.le
  have d : 0 < ⌊η*(N:ℝ)⌋ := Int.floor_pos.mpr (by linarith [inv_pos.mpr v])
  refine ⟨by exact_mod_cast w,d,v,u,rfl,?_⟩
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  have l : η⁻¹ ≤ (⌊η*(N:ℝ)⌋:ℝ) := by linarith [Int.lt_floor_add_one (η*(N:ℝ))]
  exact (inv_le_iff_one_le_mul₀' v).mp l

namespace Scales
variable (s : Scales N R η)
include s

theorem le : (R:ℝ) ≤ η*N := by rw [s.floor]; exact Int.floor_le _

theorem inside (a : |waveNo N m| < η) : |m| ≤ R := by
  have p := s.period
  rw [waveNo,abs_div,abs_of_pos (show (0:ℝ) < N by positivity),div_lt_iff₀ (by positivity)] at a
  rw [s.floor,Int.le_floor,Int.cast_abs]
  exact a.le

theorem input (a : |waveNo N m| < η) : weight R m ≤ 2 := by
  have h := s.radius
  have v : |(m:ℝ)| ≤ (R:ℝ) := by exact_mod_cast s.inside a
  rw [weight,waveNo,abs_div,abs_of_pos (show (0:ℝ) < R by positivity)]
  linarith [(div_le_one (show (0:ℝ) < R by positivity)).mpr v]

end Scales

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.scales_eventually
#print axioms MigrationGeometry.Carrier.Center.Scales.input
