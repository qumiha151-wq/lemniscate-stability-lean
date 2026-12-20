import SolitonClassification.Gap.UniformVariation

/-! # Two vanishing variation costs along any bounded-turn sequence -/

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

structure Regime (s : ℕ → Support) : Prop where
  step : Intermediate (fun n => (s n).p)
  directed : ∀ n, Directed (s n)
  bounded : ∃ C, ∀ n, |(s n).α| ≤ C

theorem tends_zero {f g : ℕ → ℝ} (c : Tendsto g atTop (𝓝 0))
    (h : ∀ n, |f n| ≤ g n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) h c

theorem tends_by_sub {f g : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun n => f n-g n) atTop (𝓝 0)) (l : Tendsto g atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  simpa only [sub_add_cancel,zero_add] using h.add l

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem thin : Tendsto (fun n => (s n).ν) atTop (𝓝 0) := a.step.thin

theorem cap : Tendsto (fun n => (s n).cap) atTop (𝓝 0) := cap_limit a.step

theorem J : Tendsto (fun n => (s n).tollJ) atTop (𝓝 0) := by
  simpa only [Support.tollJ,mul_zero] using a.step.scale.const_mul (12*budget*ceiling)

theorem L : Tendsto (fun n => (s n).tollL) atTop (𝓝 0) := by
  have h := (a.step.pitch.const_mul (16*ceiling)).add (a.step.scale.const_mul (81*budget*ceiling^2))
  rw [mul_zero,mul_zero,zero_add] at h
  exact h

theorem vary {f g : ℕ → ℝ} (c : Tendsto g atTop (𝓝 0)) (i : ∀ n, 0≤g n)
    (h : ∀ n, |f n|≤g n*(320*ceiling* |(s n).α|)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := a.bounded
  have l := c.mul_const (320*ceiling*C)
  rw [zero_mul] at l
  exact tends_zero l fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (b n) (mul_pos (by norm_num) ceiling_pos).le) (i n))

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.L
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.vary
