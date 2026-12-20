import SolitonClassification.Reflection.ClockWaves

/-! # A positive periodic speed in the mass variable on the entire real line -/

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

variable {a : ℝ} (i : a∈Ioo (0:ℝ) 1)

theorem baseline_pos (b : 0<a) (t : ℝ) : 0<baseline a t := width_pos b _

theorem baseline_c (b : 0<a) : Continuous (baseline a) :=
  (continuous_iff_continuousAt.mpr (fun t => (width_d b t).continuousAt)).comp
    (continuous_const.mul continuous_id)

theorem density_c (b : 0<a) : Continuous (density a) :=
  continuous_const.div (baseline_c b).sqrt (fun t => (Real.sqrt_pos.mpr (baseline_pos b t)).ne')

include i

theorem lower (t : ℝ) : quarterMass a≤density a t := by
  have w : baseline a t≤1 := by
    rw [baseline,width,weight_form]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (pow_lt_one₀ i.1.le i.2
      (by decide : (2:ℕ)≠0)).le) (sq_nonneg _))
  have h : √(baseline a t)≤1 := by simpa using Real.sqrt_le_sqrt w
  rw [density,le_div_iff₀ (Real.sqrt_pos.mpr (baseline_pos i.1 t))]
  exact mul_le_of_le_one_right (quarterMass_pos a).le h

theorem density_even (t : ℝ) : density a (-t)=density a t := by
  rw [density,density,baseline,baseline,width,width,mul_neg,anomaly_neg i.1,
    weight_form,weight_form,sin_neg,neg_sq]

theorem density_period : Function.Periodic (density a) 2 := by
  intro t
  rw [density,density,baseline,baseline,width,width,
    show quarterMass a*(t+2)=quarterMass a*t+2*quarterMass a by ring,anomaly_step i.1,
    weight_form,weight_form,sin_add_pi,neg_sq]

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.lower
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.density_period
