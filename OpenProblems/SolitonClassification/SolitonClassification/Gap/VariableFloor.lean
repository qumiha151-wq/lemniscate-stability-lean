import SolitonClassification.Gap.IntermediateScale

/-! # A global phase chart under the moving stress floor alone. -/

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

open Exponential

theorem floor_sq {p : Circuit} (i : 0<floor p) : floor p^2=p.minimumStress :=
  Real.sq_sqrt (Real.sqrt_pos.mp i).le

theorem floor_bound (p : Circuit) (t : ℝ) : floor p≤Orbit.s p t := by
  obtain ⟨_,_,_,m⟩ := p.least_stress
  exact sqrt_le_sqrt (m t)

theorem chart_speed (p : Circuit) (i : 0<floor p) (t : ℝ) :
    |p.slow.speed t-Orbit.s p t|≤
      floor p/2*(Circuit.universal*√2*separation p) := by
  refine (p.speed_bound (Real.sqrt_pos.mp i) le_rfl _).trans (le_of_eq ?_)
  rw [p.rate_eq,←floor_sq i,separation]
  have := p.Hp
  field_simp

theorem chart_exists (p : Circuit) (i : 0<floor p)
    (j : Circuit.universal*√2*separation p≤1) : Nonempty p.slow.Chart := by
  obtain ⟨_,_,_,m⟩ := p.least_stress
  refine p.slow.chart_exists (fun t => (Real.sqrt_pos.mp i).trans_le (m t))
    (by positivity : 0<floor p/2) ?_
  intro t
  linarith only [floor_bound p t,(abs_le.mp (chart_speed p i t)).1,
    mul_le_mul_of_nonneg_left j i.le]

namespace Intermediate
variable {p : ℕ → Circuit} (b : Intermediate p)
include b

theorem charts : ∀ᶠ n in atTop, Nonempty (p n).slow.Chart := by
  have v := b.scale.const_mul (Circuit.universal*√2)
  rw [mul_zero] at v
  exact (v.eventually_le_const zero_lt_one).mono fun n h => chart_exists _ (b.pos n) h

theorem vanishing : Tendsto (fun n => (p n).H⁻¹) atTop (𝓝 0) := by
  have h := b.scale.mul (b.thin.pow 3)
  rw [zero_mul] at h
  exact h.congr fun n => div_mul_cancel₀ _ (pow_ne_zero _ (b.pos n).ne')

theorem high : Tendsto (fun n => (p n).H) atTop atTop := by
  have v := tendsto_nhdsWithin_iff.mpr ⟨b.vanishing,
    (show ∀ᶠ n in atTop, (p n).H⁻¹∈Ioi (0:ℝ) from
      Eventually.of_forall fun n => inv_pos.mpr (p n).Hp)⟩
  simpa only [Function.comp_def,inv_inv] using! tendsto_inv_nhdsGT_zero.comp v

end Intermediate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.chart_exists
#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.charts
#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.high
