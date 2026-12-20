import SolitonClassification.Limits.GeometricTail

/-! # Optimize the number of moments and absorb the rotation error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Laws
variable {d : Frame} {r b : ℝ} (s : Laws d r b)

theorem dyadic {J : ℝ} (q : s.Bounded J) (h : 8196*opening J≤r) (k : ℕ)
    (a : (1+(k:ℝ))*step J≤r) : |b| ≤ (1/2:ℝ)^k := by
  have i := opening_pos q.large
  have t := s.iterate q k (n:=1) le_rfl (by rwa [Nat.cast_one])
  have z := s.absorb_bound q (by positivity) t
  apply le_of_mul_le_mul_left _ i
  linarith only [z,mul_le_mul_of_nonneg_right h (abs_nonneg b)]

def threshold (J : ℝ) := max (8196*opening J) (2*step J)
def exponent (J : ℝ) := Real.log 2/(2*step J)

theorem exponent_pos {J : ℝ} (u : 1≤J) : 0 < exponent J :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (step_pos u))

private theorem dyadic_floor (x : ℝ) :
    (1/2:ℝ)^⌊x⌋₊ ≤ 2*Real.exp (-Real.log 2*x) := by
  have e := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have y := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le e.le
  have g := (Real.exp_le_exp.mpr
    (show (⌊x⌋₊:ℝ)*(-Real.log 2) ≤ Real.log 2+ -Real.log 2*x by linarith only [y]))
  rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num),←one_div] at g
  exact g

theorem exponential {J : ℝ} (q : s.Bounded J) (h : threshold J≤r) :
    |b| ≤ 2*Real.exp (-exponent J*r) := by
  have p := s.rp
  have i := step_pos q.large
  obtain ⟨t,u⟩ := max_le_iff.mp h
  let x := r/(2*step J)
  have v := (le_div_iff₀ (show 0<2*step J by positivity)).mp
    (show (⌊x⌋₊:ℝ) ≤ r/(2*step J) from Nat.floor_le (by positivity))
  apply (s.dyadic q t ⌊x⌋₊ (by linarith only [v,u])).trans
  rw [show -exponent J*r= -Real.log 2*x by unfold exponent x;ring]
  exact dyadic_floor x

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.dyadic
#print axioms ClosedSimilarity.Limits.Exponential.Laws.exponent_pos
#print axioms ClosedSimilarity.Limits.Exponential.Laws.exponential
