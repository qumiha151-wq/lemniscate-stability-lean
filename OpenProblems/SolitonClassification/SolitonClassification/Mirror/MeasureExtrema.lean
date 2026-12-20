import SolitonClassification.Mirror.WholeWidth

/-! # Both extrema converge even when the first mark is the lower one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Run
variable {σ a : ℝ} {n : ℕ} {P : ℕ → Journey} (h : Run σ a n P)
include h

theorem bounds {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, |upper (P j)-ceilingW a|<ε ∧ |lower (P j)-floorW a|<ε := by
  have d : (n:ℝ)≠0 := by exact_mod_cast h.quarters.ne'
  filter_upwards [h.width_close i] with j e
  obtain ⟨x,u⟩ := (top_value (P j)).1
  obtain ⟨y,l⟩ := (bottom_value (P j)).1
  have xu := (abs_lt.mp (e x)).2
  have yl := (abs_lt.mp (e y)).1
  rw [u] at xu
  rw [l] at yl
  have p := abs_lt.mp (e (1/n))
  rw [mul_one_div_cancel d,stripe_one h.axis.1] at p
  have b := (top_value (P j)).2 (mem_range_self (f:=(P j).arc.w) (1/(n:ℝ)))
  have v := (bottom_value (P j)).2 (mem_range_self (f:=(P j).arc.w) (1/(n:ℝ)))
  have g : lower (P j)≤1 := (bottom_value (P j)).2 ⟨0,(P j).w_zero⟩
  have m := upper_one (P j)
  rw [abs_lt,abs_lt]
  refine ⟨⟨?_,by linarith [(stripe_bounds a (n*x)).2]⟩,
    ⟨by linarith [(stripe_bounds a (n*y)).1],?_⟩⟩
  · rw [lt_sub_iff_add_lt',←lt_sub_iff_add_lt,ceilingW,max_lt_iff]
    constructor <;> linarith [p.1]
  rw [sub_lt_iff_lt_add',←sub_lt_iff_lt_add,floorW,lt_min_iff]
  constructor <;> linarith [p.2]

theorem maximum : Tendsto (fun j => upper (P j)) atTop (𝓝 (ceilingW a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [h.bounds i] with j b
  rw [Real.dist_eq];exact b.1

theorem minimum : Tendsto (fun j => lower (P j)) atTop (𝓝 (floorW a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [h.bounds i] with j b
  rw [Real.dist_eq];exact b.2

end Run

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.maximum
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.minimum
