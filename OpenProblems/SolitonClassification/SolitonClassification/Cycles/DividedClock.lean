import SolitonClassification.Cycles.FirstVertex

/-! # The time and generator parameters for a fixed divisor of both counts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {δ : ℝ} {N d k : ℕ} {p : ℕ → Profile} {m : ℕ → ℕ}
    (v : LongSeries δ N p (fun n => d*m n))

include v

theorem indices (j : 0<d) : Tendsto m atTop atTop := by
  apply tendsto_atTop.2
  intro l
  filter_upwards [v.many.eventually (eventually_ge_atTop (d*l))] with n e
  exact le_of_mul_le_mul_left e j

theorem divided_clock (j : 0<d) (c : d*k=2*N) :
    Tendsto (fun n => duration (p n) (m n)) atTop (𝓝 (elapsedAt (2*k) target)) := by
  have h := (v.mass.div_const (d:ℝ)).mul_const 2
  rw [total_mass c j] at h
  apply h.congr
  intro n
  have u := twice_mass (p n) (d*m n)
  rw [duration]
  push_cast at u
  field_simp
  linarith

omit v in
theorem coefficients {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W) :
    Tendsto (fun n => ((p n).a-1,(p n).b)) atTop (𝓝 (0,0)) := by
  have y : Tendsto (fun n => (p n).D) atTop (𝓝 1) := a.gen
  have u := ((Complex.continuous_re.tendsto _).comp y).sub_const 1
  have w := (Complex.continuous_im.tendsto _).comp y
  simpa [Function.comp_def,Profile.D] using! u.prodMk_nhds w

theorem control_limit {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (j : 0<d) (c : d*k=2*N) :
    Tendsto (fun n => controls (p n) (m n)) atTop (𝓝 (center (elapsedAt (2*k) target))) :=
  ((divided_clock v j c).prodMk_nhds v.large.inv_tendsto_atTop).prodMk_nhds (coefficients a)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.divided_clock
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.control_limit
