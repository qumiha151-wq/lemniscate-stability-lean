import LengthGrowth.TwoEnds.ArmBounds

/-! # A boundary displacement supported in the constant part of the profile -/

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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

def tail (l s : ℝ) := 1 - cutoff l s

def coord (l b s : ℝ) := s + b * tail l s

def change (i : ℕ) (l b s : ℝ) := -b * iteratedDeriv i (cutoff l) s

def jac (l b s : ℝ) := 1 + change 1 l b s

def drift (l w b r s : ℝ) := r * tail l s - b * Join.rate l w s

theorem space (l b s : ℝ) : HasDerivAt (coord l b) (jac l b s) s := by
  have k := ((cutoff_smooth l).differentiable (by simp) s).hasDerivAt
  apply ((hasDerivAt_id' s).add ((k.const_sub 1).const_mul b)).congr_deriv
  rw [jac,change,iteratedDeriv_one]
  ring

theorem time {f : ℝ → ℝ} (hL : 1 ≤ L t) (p : HasDerivAt L w t)
    (q : HasDerivAt f r t) (s : ℝ) :
    HasDerivAt (fun t => coord (L t) (f t) s) (drift (L t) w (f t) r s) t := by
  apply ((q.mul ((cutoff_time hL p s).const_sub 1)).const_add s).congr_deriv
  rw [drift,tail]
  ring

theorem origin (hl : 1 ≤ l) (b : ℝ) (hs : s ≤ 11*l/20) :
    coord l b s = s ∧ jac l b s = 1 ∧ drift l w b r s = 0 := by
  simp [coord,tail,cutoff_one hl hs,jac,change,cutoff_out hl (.inl hs) (by decide : 0 < 1),
    drift,rate_out hl w (.inl hs)]

theorem last (hl : 1 ≤ l) (b : ℝ) (hs : 3*l/4 ≤ s) :
    coord l b s = s+b ∧ jac l b s = 1 ∧ drift l w b r s = r := by
  simp [coord,tail,cutoff_zero hl hs,jac,change,cutoff_out hl (.inr hs) (by decide : 0 < 1),
    drift,rate_out hl w (.inr hs)]

theorem change_bound (hl : 1 ≤ l) (b s : ℝ) {i : ℕ} (p : 0 < i) (q : i ≤ 4) :
    |change i l b s| ≤ |b| * Join.bound / l := by
  rw [change,abs_mul,abs_neg,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cutoff_small hl s p q) (abs_nonneg _)

theorem positive (hl : 1 ≤ l) (hb : |b| * Join.bound ≤ 1/2) (s : ℝ) :
    1/2 ≤ jac l b s := by
  have k := (change_bound hl b s (by decide : 0 < 1) (by decide)).trans
    ((div_le_self (mul_nonneg (abs_nonneg _) bound_nonneg) hl).trans hb)
  rw [jac]
  linarith [(abs_le.mp k).1]

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.space
#print axioms LengthGrowth.TwoEnds.Motion.Chart.time
#print axioms LengthGrowth.TwoEnds.Motion.Chart.origin
#print axioms LengthGrowth.TwoEnds.Motion.Chart.last
#print axioms LengthGrowth.TwoEnds.Motion.Chart.positive
