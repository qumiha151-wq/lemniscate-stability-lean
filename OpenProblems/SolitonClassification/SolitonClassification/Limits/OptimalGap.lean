import SolitonClassification.Limits.LevelDistance

/-! # A global quadratic gap above the optimal elliptic coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def optimum := Classical.choose minimum.exists

theorem optimum_spec : optimum∈Ioo (0:ℝ) 1 ∧ angle optimum=bottom :=
  Classical.choose_spec minimum.exists

theorem optimal_pair : paired optimum optimum := by
  have i := angle_square optimum
  rw [optimum_spec.2,sub_self,mul_zero,eq_comm,mul_eq_zero,or_iff_right K_pos.ne',
    sq_eq_zero_iff,tilt] at i
  unfold paired
  linarith only [i]

theorem lower_angle (t : ℝ) : bottom≤angle t := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ)<4) slope_pos)
  rw [angle_square]
  exact mul_nonneg K_pos.le (sq_nonneg _)

theorem optimal_distance {t : ℝ} (i : t∈Ioc (0:ℝ) 1) :
    gapFactor optimum optimum*(t^2-optimum^2)^2≤angle t-bottom := by
  have h := level_distance optimum_spec.1 optimum_spec.1 i optimal_pair
  rw [optimum_spec.2,abs_of_nonneg (sub_nonneg.mpr (lower_angle t)),
    mul_assoc,←sq,sq_abs] at h
  exact h

theorem measured_lower {δ ε B : ℝ} {p : Profile} {u : ℝ}
    (d : 0<δ) (b : Returns δ B p u) (h : Estimate p u ε) :
    bottom+gapFactor optimum optimum*(p.minimumStress-optimum^2)^2-ε<measuredAngle p u := by
  obtain ⟨i,j⟩ := ratio_range b d
  have k := optimal_distance i
  rw [j] at k
  have t := (abs_lt.mp h.inflection).1
  unfold countError at t
  linarith only [t,k]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.optimal_pair
#print axioms ClosedSimilarity.Limits.Selected.lower_angle
#print axioms ClosedSimilarity.Limits.Selected.optimal_distance
#print axioms ClosedSimilarity.Limits.Selected.measured_lower
