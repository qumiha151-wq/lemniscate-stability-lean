import PenalizedMigration.Carrier.IntrusionArea

/-! # A single scalar test for the whole image and an explicit bound on the extreme point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}
variable {f g k : ℝ → ℝ} {x y H : ℝ}

def test (v : ℂ) (H : ℝ) (X : ℝ → ℂ) :=
  area v H X + (area v H X / length X)^2

theorem length_pos (d : ContDiff ℝ 1 X) (q : ∀ t, deriv X t ≠ 0) : 0 < length X := by
  have c := (d.continuous_deriv le_rfl).norm
  obtain ⟨x,_,j⟩ := cell_compact.exists_isMinOn ⟨0,left_mem⟩ c.continuousOn
  have i := intervalIntegral.integral_mono_on period_pos.le
    ((continuous_const (y := ‖deriv X x‖)).intervalIntegrable (μ := volume) _ _)
    (c.intervalIntegrable _ _) (fun _ u => j u)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at i
  exact (mul_pos period_pos (norm_pos_iff.mpr (q x))).trans_le i

theorem below_average {φ : ℂ → ℝ} (h : Continuous φ) (d : ContDiff ℝ 1 X)
    (q : 0 < length X) : ∃ x ∈ cell, φ (X x) ≤ measure X φ / length X := by
  have c := h.comp d.continuous
  have b := (d.continuous_deriv le_rfl).norm
  obtain ⟨x,i,l⟩ := cell_compact.exists_isMinOn ⟨0,left_mem⟩ c.continuousOn
  refine ⟨x,i,?_⟩
  rw [le_div_iff₀ q,measure,prim,length,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on period_pos.le
    ((continuous_const.mul b).intervalIntegrable _ _) ((c.mul b).intervalIntegrable _ _)
    (fun _ e => mul_le_mul_of_nonneg_right (l e) (norm_nonneg _))

theorem depth_bound (u : ‖v‖ = 1) (H : ℝ) (p : Function.Periodic X (2*π))
    (d : ContDiff ℝ 1 X) (q : 0 < length X) (j : y ∈ cell) :
    depth v H X y ^ 2 ≤ test v H X := by
  obtain ⟨x,i,l⟩ := below_average (sensor_cont v H ramp_cont) d q
  have m : depth v H X x ≤ area v H X / length X := l
  unfold test
  linarith [depth_cost u H p d i j,pow_le_pow_left₀ (depth_nn _ _ _ _) m 2]

theorem half_plane (u : ‖v‖ = 1) (p : Function.Periodic X (2*π))
    (d : ContDiff ℝ 1 X) (q : 0 < length X) (e : 0 < a)
    (k : test v H X < a^2) : H - a < bottom v X := by
  obtain ⟨x,i,l⟩ := (has_bottom v d.continuous).1
  have j := (depth_bound u H p d q i).trans_lt k
  have b : H - height v (X x) ≤ depth v H X x := le_max_left _ _
  rw [l]
  nlinarith

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.depth_bound
#print axioms MigrationGeometry.Carrier.Gap.Penalty.half_plane
