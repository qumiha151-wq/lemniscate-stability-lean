import Migration.Carrier.ProfileLimits

/-! # Initial bending energy grows quadratically, with its exact leading coefficient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z : ℝ → ℂ} {X : ℕ → ℝ → ℂ}

def coefficient (Z : ℝ → ℂ) := stress * drift^2 * prim (fun s => ‖Z s‖⁻¹) (2*π)

namespace Match

theorem positive (h : Match Z X) : 0 < coefficient Z := by
  apply mul_pos (mul_pos stress_pos (sq_pos_of_pos drift_pos))
  have c : Continuous (fun s => ‖Z s‖⁻¹) := h.cont.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (h.reg s))
  exact intervalIntegral.integral_pos period_pos c.continuousOn
    (fun s _ => by positivity) ⟨0,left_mem,inv_pos.mpr (norm_pos_iff.mpr (h.reg _))⟩

theorem energy_limit (h : Match Z X) :
    Tendsto (fun n => energy (normalize n (X n))/(n:ℝ)^2) atTop (𝓝 (coefficient Z)) := by
  have b := (tendsto_const_nhds (x := drift/2)).mul h.curvature_mean
  rw [show drift/2*(2*stress*drift*prim (fun s => ‖Z s‖⁻¹) (2*π)) = coefficient Z by
    unfold coefficient; ring] at b
  apply b.congr'
  filter_upwards [h.smooth,eventually_gt_atTop 0] with n d p
  exact (energy_formula p d).symm

theorem divergence (h : Match Z X) : Tendsto (fun n => energy (normalize n (X n))) atTop atTop := by
  have j : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply (h.energy_limit.pos_mul_atTop h.positive j).congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  exact div_mul_cancel₀ _ (by positivity)

theorem length_limit (h : Match Z X) :
    Tendsto (fun n => length (normalize n (X n))) atTop
      (𝓝 (drift⁻¹ * prim (fun s => ‖Z s‖) (2*π))) := by
  apply ((tendsto_const_nhds (x := drift⁻¹)).mul h.speed_mean).congr'
  filter_upwards [h.smooth,eventually_gt_atTop 0] with n d p
  exact (length_formula p (d.differentiable (by decide))).symm

theorem both {Y : ℝ → ℂ} (h : Match (deriv Y) X) :
    Tendsto (fun n => length (normalize n (X n))) atTop (𝓝 (length Y / drift)) ∧
    Tendsto (fun n => energy (normalize n (X n))/(n:ℝ)^2) atTop
      (𝓝 (drift/2 * mean (fun s => k s^2) * ∫ s in (0:ℝ)..2*π, ‖deriv Y s‖⁻¹)) ∧
    0 < coefficient (deriv Y) ∧ Tendsto (fun n => energy (normalize n (X n))) atTop atTop := by
  rw [square_mean,div_eq_inv_mul (length Y),show drift/2 * (2*stress*drift) =
    stress*drift^2 by ring]
  exact ⟨h.length_limit,h.energy_limit,h.positive,h.divergence⟩

end Match
end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.Match.both
