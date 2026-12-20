import LengthGrowth.TwoEnds.HalfAngles

/-! # The exact turn on every period of the angle lift -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {u : ℝ → ℝ} {d : ℝ}


theorem period_primitive (c : Continuous f) (p : Function.Periodic f 4) (b x : ℝ) :
    (∫ t in b..x+4, f t) - (∫ t in b..x, f t) = ∫ t in (0:ℝ)..4, f t := by
  rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    p.intervalIntegral_add_eq x 0,zero_add]

theorem Matched.half_turn (e : Matched n M L k) (c : Continuous k) :
    Join.phase L k (-M) = n*π := by
  rw [← angle_gap c 0,angle,angle,add_sub_add_left_eq_sub]
  exact e.1

theorem Matched.total_turn (e : Matched n M L k) (c : Continuous k)
    (t : Continuous (doubled M L k)) (x : ℝ) :
    azimuth M L k (x+4) = azimuth M L k x + n*(2*π) := by
  have p : Function.Periodic (fun y => rate M L*doubled M L k y) 4 :=
    (folded_period (k ∘ across M L)).comp (fun z => rate M L*z)
  have r (y : ℝ) : azimuth M L k (y+4)-azimuth M L k y =
      ∫ u in (0:ℝ)..4, rate M L*doubled M L k u :=
    period_primitive (continuous_const.mul t) p 2 y
  have a : azimuth M L k 0 = -(n*π) := by
    rw [azimuth_left (by norm_num : (0:ℝ) ∈ Icc 0 2), show across M L 0 = -M by simp [across],
      e.half_turn c]
  have b := r 0
  rw [zero_add,azimuth_right (by norm_num : (4:ℝ) ∈ Icc 2 4),sub_self,a] at b
  linarith only [r x,b]

theorem azimuth_smooth (t : ContDiff ℝ ∞ (doubled M L k)) :
    ContDiff ℝ ∞ (azimuth M L k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (azimuth_d t.continuous x).differentiableAt,?_⟩
  rw [show deriv (azimuth M L k) = fun x => rate M L*doubled M L k x from
    funext fun x => (azimuth_d t.continuous x).deriv]
  exact contDiff_const.mul t

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.period_primitive
#print axioms LengthGrowth.TwoEnds.Matched.total_turn
#print axioms LengthGrowth.TwoEnds.azimuth_smooth
