import SolitonClassification.Limits.RecoverMoments

/-! # Normalize by the rough bounds to obtain a uniform contraction -/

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

def step (J : ℝ) := 8192*fastCost*J

def Normal (J : ℝ) (n : ℕ) (A : ℝ) := s.Raw n (J^(n+1)*A)

theorem step_pos {J : ℝ} (u : 1≤J) : 0 < step J := by
  unfold step;have := fastCost_pos;positivity

private theorem step_arithmetic {J A : ℝ} {n : ℕ}
    (u : 1≤J) (v : 0≤A) (p : 0<r) (a : ((n:ℝ)+1)*step J ≤ r) :
    4096*(fastCost*(n+1:ℝ)*(J^(n+1+1)*A+J^(n+1+1)* |b|)/r+J^(n+1)* |b|) ≤
      J^(n+1)*(A/2+4097* |b|) := by
  have z := mul_le_mul_of_nonneg_right a
    (show 0≤A+ |b| by positivity)
  rw [step] at z
  rw [pow_succ J (n+1)]
  field_simp
  linarith only [z,mul_nonneg p.le (abs_nonneg b)]

theorem contract {J A : ℝ} {n : ℕ} (q : s.Bounded J) (nn : 1≤n)
    (v : 0≤A) (a : ((n:ℝ)+1)*step J≤r) (h : s.Normal J (n+1) A) :
    s.Normal J n (A/2+4097* |b|) := by
  have i := q.large
  have j := fastCost_pos
  have p := s.rp
  have z := s.oscillation (by positivity) (by positivity) h (q.tilt (n+1))
  exact Frame.Dom.weaken (s.recover nn (by positivity) (by positivity) z (q.tilt n))
    le_rfl (step_arithmetic i v p a)

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.contract
