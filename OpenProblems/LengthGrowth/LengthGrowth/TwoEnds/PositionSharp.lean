import LengthGrowth.TwoEnds.PositionBound

/-! # The inverse square root damping constant is optimal -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {p q : Speed}

theorem final_inner (k : 0 < η) (p : Speed) :
    finalPosition η p = inner ℝ (tail k 0) p := (tail_pairing k p le_rfl).symm

theorem final_bound (k : 0 < η) (p : Speed) :
    |finalPosition η p| ≤ ‖integrate k p‖ := by
  refine le_of_tendsto (position_tendsto k p).abs (Eventually.of_forall fun t => ?_)
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm (integrate k p) t

theorem integrate_norm (k : 0 < η) : ‖integrate k‖ = (sqrt η)⁻¹ := by
  apply le_antisymm (integrate_bound k)
  have e := (final_bound k (tail k 0)).trans ((integrate k).le_opNorm (tail k 0))
  rw [final_inner k,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),
    tail_norm k le_rfl] at e
  have f : fade η 0 = 1 := by simp [fade]
  rw [f,one_div,sq] at e
  exact le_of_mul_le_mul_right e (by positivity)

theorem representative {f : ℝ → ℝ} (e : ⇑p =ᵐ[half] f) (ht : 0 ≤ t) :
    position η p t = ∫ s in (0:ℝ)..t, fade η s * f s := by
  rw [position,max_eq_left ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp e] with s hs r
  rw [uIoc_of_le ht] at r
  exact congrArg (fade η s * ·) (hs r.1)

theorem position_smooth_rate {f : ℝ → ℝ} (e : ⇑p =ᵐ[half] f) (c : Continuous f)
    (ht : 0 < t) : HasDerivAt (position η p) (fade η t * f t) t := by
  have g := (fade_cont η).mul c
  refine (intervalIntegral.integral_hasDerivAt_right (g.intervalIntegrable 0 t)
    (g.stronglyMeasurable.stronglyMeasurableAtFilter) g.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  exact representative e hr.le

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.final_inner
#print axioms LengthGrowth.TwoEnds.Motion.integrate_norm
#print axioms LengthGrowth.TwoEnds.Motion.position_smooth_rate
