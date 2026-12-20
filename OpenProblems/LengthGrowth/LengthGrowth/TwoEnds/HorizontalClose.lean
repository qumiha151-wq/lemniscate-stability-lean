import LengthGrowth.TwoEnds.PeriodLift

/-! # The affine-axis condition cancels the displacement along the common tangent -/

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


theorem Matched.chord_zero (e : Matched n M L k) (c : Continuous k) :
    (∫ x in -M..L, cos (Join.phase L k x)) = 0 := by
  have j (x : ℝ) : cos (Join.phase L k x) = cos (n*π)*cos (Join.phase (-M) k x) := by
    have d : Join.phase L k x = Join.phase L k (-M) + Join.phase (-M) k x := by
      unfold Join.phase
      rw [add_comm,intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
    rw [d,e.half_turn c,cos_add,sin_int_mul_pi,zero_mul,sub_zero]
  have v : Continuous (fun x => cos (Join.phase L k x)) := continuous_cos.comp (phase_cont L c)
  have z := intervalIntegral.integral_interval_sub_left (μ:=volume) (v.intervalIntegrable 0 L)
    (v.intervalIntegrable 0 (-M))
  rw [← z,sub_eq_zero]
  change position L k = _
  simp_rw [j]
  rw [intervalIntegral.integral_const_mul]
  exact e.2

theorem Matched.cos_mean (e : Matched n M L k) (c : Continuous k) :
    (∫ x in (0:ℝ)..2, rate M L*cos (azimuth M L k x)) = 0 := by
  have d : EqOn (fun x => rate M L*cos (azimuth M L k x))
      (fun x => rate M L*cos (Join.phase L k (across M L x))) (uIcc (0:ℝ) 2) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    intro x i
    simp only [azimuth_left i,cos_neg]
  rw [intervalIntegral.integral_congr d,across_integral M L (fun s => cos (Join.phase L k s)),
    show across M L 0 = -M by simp [across],show across M L 2 = L by unfold across; ring]
  exact e.chord_zero c

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Matched.chord_zero
#print axioms LengthGrowth.TwoEnds.Matched.cos_mean
