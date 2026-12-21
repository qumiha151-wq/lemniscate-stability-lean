import LengthGrowth.TwoEnds.ResidualContinuity

/-! # One decaying envelope for the independent field and speed errors -/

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

variable {i : ℝ}

theorem fade_lift {X : Type} [NormedAddCommGroup X] {f : ℝ → X} (k : 0 < η)
    (c : AEStronglyMeasurable f half) (r : ∀ᵐ t ∂half, ‖f t‖ ≤ A * fade η t) :
    ∃ U : Lp X 2 half, ⇑U =ᵐ[half] f ∧ ‖U‖ ≤ A * (sqrt η)⁻¹ := by
  have m : MemLp f 2 half := ((fade_mem k).const_mul A).mono' c r
  refine ⟨m.toLp _,m.coeFn_toLp,?_⟩
  have h : ‖tail k 0‖ = (sqrt η)⁻¹ := by simp [tail_norm k (le_refl (0:ℝ)),fade]
  rw [← h]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.coeFn_toLp,tail_ae k 0,r,half_pos] with t u v e ht
  rw [u,v,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),Real.norm_eq_abs,
    abs_of_pos (fade_pos _ _)]
  exact e

theorem decay_weight (hl : R/2 ≤ l) (hη : 0 ≤ η) (k : η ≤ w/1024) (j : i ≤ η) (ht : 0 ≤ t) :
    exp (i*t) * damp (lengthAt l w t) ≤ exp (-(1/512)*R) * fade η t := by
  rw [damp,fade,lengthAt,max_eq_left ht,← exp_add,← exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right k ht,mul_le_mul_of_nonneg_right j ht]

theorem static_bounds (h : Matching.Front a) (k : 0 < η) (j : η ≤ a.w/1024) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 2 ≤ R → ∀ l, R/2 ≤ l → ∀ t, 0 ≤ t →
      exp (η*t) * endNorm (lengthAt l a.w t) (staticField a l t) ≤
        C * exp (-(1/512)*R) * fade η t ∧
      |exp ((η/2)*t) * staticRate a l t| ≤ C * exp (-(1/512)*R) * fade η t := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  obtain ⟨C,b,q⟩ := arm_cost h
  refine ⟨C,b,fun R r l p t ht => ?_⟩
  have e : 1 ≤ lengthAt l a.w t := (show 1 ≤ l by linarith).trans (length_min hw _ _)
  have z (i : ℝ) (hi : i ≤ η) : exp (i*t) * armCost a (lengthAt l a.w t) ≤
      C * exp (-(1/512)*R) * fade η t := by
    refine (mul_le_mul_of_nonneg_left (q _ e) (exp_pos _).le).trans ?_
    rw [mul_left_comm,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (decay_weight p k.le j hi ht) b.le
  constructor
  · rw [endNorm,← intervalIntegral.integral_of_le (zero_le_one.trans e)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (exp_pos _).le).trans (z η le_rfl)
  rw [staticRate,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _))
    (exp_pos _).le).trans (z (η/2) (by linarith))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.fade_lift
#print axioms LengthGrowth.TwoEnds.Motion.decay_weight
#print axioms LengthGrowth.TwoEnds.Motion.static_bounds
