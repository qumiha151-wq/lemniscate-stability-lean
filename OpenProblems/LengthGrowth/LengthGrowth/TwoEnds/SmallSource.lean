import LengthGrowth.TwoEnds.ClosureLipschitz
import LengthGrowth.ActualFlow.ReadContract

/-! # The small source ball and uniform absorption of polynomial factors -/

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

variable {x y : Sources}

def radius (R : ℝ) := exp (-(R/1024))

theorem radius_pos (R : ℝ) : 0 < radius R := exp_pos _

theorem radius_sq (R : ℝ) : radius R ^ 2 = exp (-(1/512)*R) := by
  rw [radius,sq,← exp_add]
  congr 1
  ring

theorem radius_power (A : ℝ) (j : ℕ) :
    Tendsto (fun R : ℝ => A * R^j * radius R) atTop (𝓝 0) := by
  have v : Tendsto (fun R : ℝ => R/1024) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp v).const_mul
    (A*1024^j)
  rw [mul_zero] at e
  apply e.congr
  intro R
  simp only [Function.comp_apply,radius]
  rw [← mul_assoc, mul_assoc A _ ((R/1024)^j),← mul_pow]
  congr 3
  ring

theorem absorb_power (A : ℝ) (j : ℕ) {b : ℝ} (p : 0 < b) :
    ∀ᶠ R : ℝ in atTop, A * R^j * radius R ≤ b :=
  (radius_power A j).eventually (ge_mem_nhds p)

theorem absorb_base (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, A * exp (-(1/512)*R) ≤ radius R / 2 := by
  filter_upwards [absorb_power A 0 (by norm_num : (0:ℝ) < 1/2)] with R h
  rw [pow_zero,mul_one] at h
  rw [← radius_sq,sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (radius_pos _).le).trans_eq (by ring)

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.radius_power
#print axioms LengthGrowth.TwoEnds.Motion.absorb_power
#print axioms LengthGrowth.TwoEnds.Motion.absorb_base
