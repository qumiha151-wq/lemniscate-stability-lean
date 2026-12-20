import SolitonClassification.Reflection.ScaledArclength

/-! # Limit of the least support period measured in units of peak stress -/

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

omit s in
def duration (q : Profile) (n : ℕ) := q.c.period/(n*q.A)

omit s in
theorem time_two {a : ℝ} (i : a∈Ioo (0:ℝ) 1) : time a 2=lengthAt a π := by
  have w : angleAt a (time a 2)=π := by
    rw [angleAt,phase_time i,show quarterMass a*2=0+2*quarterMass a by ring,
      anomaly_step i.1,anomaly_zero i.1,zero_add]
  exact ((parameter_unique i _ π).mpr w.symm).symm

theorem duration_eq : ∀ᶠ j in atTop,
    duration (X j) (N j)=(P j).length/(X j).A ∧
      IsLeast {L | (X j).SupportLap L} (duration (X j) (N j)) := by
  filter_upwards [s.closed,s.toSequence.primitive] with j k v
  obtain ⟨h,w⟩ := k
  rw [w]
  have y : duration ((P j).realize h) (N j)=(P j).length/((P j).realize h).A := by
    have n : (N j:ℝ)≠0 := by exact_mod_cast h.2.1.ne'
    change (N j:ℝ)*(P j).length/(N j*((P j).realize h).A)=_
    rw [mul_div_mul_left _ _ n]
  rw [y]
  exact ⟨rfl,(P j).support_period h.2.1 h.closes,fun x k => (P j).least_lap v h x k⟩

theorem duration_limit :
    Tendsto (fun j => duration (X j) (N j)) atTop (𝓝 (lengthAt a π)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [duration_eq s,clock_local s (B:=2) i] with j v h
  rw [v.1,←time_two s.ratio,dist_comm,Real.dist_eq]
  exact h 2 (by norm_num)

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.duration_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.duration_limit
