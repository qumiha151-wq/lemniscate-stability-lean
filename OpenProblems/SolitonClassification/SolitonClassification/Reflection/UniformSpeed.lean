import SolitonClassification.Reflection.LimitingDensity

/-! # All sampled phase speeds converge uniformly in the measured scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem speed_quarter :
    TendstoUniformlyOn (fun j t => (P j).speed t/(X j).A) (density a) atTop (Icc (0:ℝ) 1) := by
  obtain ⟨V,w,k⟩ := speed_path s
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_path V) ε i]
    with j v t h
  have y := v t h
  rw [dist_eq_norm] at y
  rw [←k j t h,←w t h (phase (P j).j*t),dist_eq_norm]
  exact lt_of_le_of_lt ((slice V ⊤ t-slice V j t).norm_coe_le_norm
    ((phase (P j).j*t:ℝ):AddCircle cycle)) y

theorem speeds :
    TendstoUniformly (fun j t => (P j).speed t/(X j).A) (density a) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (speed_quarter s) ε i]
    with j v t
  obtain ⟨x,k,h⟩ := Hits.range_even
    (f:=fun r => (density a r,(P j).speed r))
    (fun r => by simp only [density_period s.ratio r,(P j).speed_p r])
    (fun r _ => by simp only [density_even s.ratio r,(P j).speed_even r]) t
  rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  exact v x k

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.speeds
