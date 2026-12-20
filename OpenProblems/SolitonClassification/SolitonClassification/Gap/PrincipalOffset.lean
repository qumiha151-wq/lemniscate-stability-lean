import SolitonClassification.Gap.ClosestHalf

/-! # The distance to the nearest half turn tends to zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

structure FineTurn (x h : ℕ → ℝ) : Prop where
  small : Tendsto h atTop (𝓝 0)
  bounded : ∃ B, ∀ n, |x n|≤B
  limit : Tendsto (fun n => spinSlope (x n) (h n)) atTop (𝓝 ((slopeGap:ℂ)*Complex.I))

namespace FineTurn
variable {x h : ℕ → ℝ} (a : FineTurn x h)
include a

theorem active : ∀ᶠ n in atTop, x n≠0 ∧ h n≠0 := by
  filter_upwards [a.limit.eventually_ne positive_slope] with n t
  constructor
  · intro v
    simp [spinSlope,v] at t
  · intro v
    simp [spinSlope,v] at t

theorem product : Tendsto (fun n => h n*x n) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := a.bounded
  have l := a.small.abs.mul_const B
  rw [abs_zero,zero_mul] at l
  exact tends_zero l fun n => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b n) (abs_nonneg _)

theorem exponential : Tendsto (fun n => spin (2*x n)) atTop (𝓝 1) := by
  have w := (a.limit.mul a.product.ofReal).add_const 1
  rw [Complex.ofReal_zero,mul_zero,zero_add] at w
  apply w.congr'
  filter_upwards [a.active] with n t
  have v : (h n:ℂ)*(x n:ℂ)≠0 := by exact_mod_cast mul_ne_zero t.2 t.1
  rw [spinSlope,Complex.ofReal_mul,div_mul_cancel₀ _ v,sub_add_cancel]

theorem residual : Tendsto (fun n => 2*offset (x n)) atTop (𝓝 0) := by
  have l := (continuous_arccos.tendsto _).comp ((Complex.continuous_re.tendsto _).comp a.exponential)
  rw [Complex.one_re,arccos_one] at l
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (l.congr fun n => read_offset _)

end FineTurn

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.FineTurn.exponential
#print axioms ClosedSimilarity.Limits.Selected.Gap.FineTurn.residual
