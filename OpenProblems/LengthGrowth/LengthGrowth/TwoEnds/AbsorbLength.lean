import LengthGrowth.TwoEnds.ControlVariation

/-! # Absorbing the expanding length into part of the exponential weight -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

def factor (w δ : ℝ) := 2 + w/δ
def top : Budget a η C := fun S t => S.R * amp S t

theorem factor_pos {δ : ℝ} (hw : 0 < w) (p : 0 < δ) : 0 < factor w δ := by
  unfold factor
  positivity

theorem lin_time {δ : ℝ} (p : 0 < δ) (t : ℝ) : t * exp (-δ*t) ≤ δ⁻¹ := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply (le_of_eq (show t = δ⁻¹ * (δ*t) by field_simp)).trans
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (δ*t)]) (by positivity)

theorem Strip.absorb (S : Strip a η C) {δ : ℝ} (p : 0 < δ) (ht : 0 ≤ t) :
    S.len t * exp (-δ*t) ≤ factor a.w δ * S.R := by
  have e : exp (-δ*t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have w := S.speed
  have h := mul_le_of_le_one_right (zero_le_one.trans S.initial) e
  have j := mul_le_mul_of_nonneg_left (lin_time p t) w.le
  have i := le_mul_of_one_le_right (show 0 ≤ a.w/δ by positivity)
    (show 1 ≤ S.R by linarith [S.long])
  rw [Strip.len,lengthAt,max_eq_left ht,factor]
  rw [div_eq_mul_inv] at i ⊢
  nlinarith only [h,j,i,S.start.2]

theorem Control.absorb (p : Control (across small) F) (h : Matching.Front a)
    (k : 0 < η) : Control top F := by
  have w : 0 < a.w := by linarith [h.freq.1]
  apply p.compare (factor_pos w k)
  intro S t ht
  have e := mul_le_mul_of_nonneg_right (S.absorb k ht) (S.amp_pos t).le
  simp only [across,small,top,amp] at *
  linarith only [e]

theorem Control.long (p : Control amp F) : Control top F :=
  p.grow fun S t _ => le_mul_of_one_le_left (S.amp_pos t).le (by linarith [S.long])

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.absorb
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.absorb
