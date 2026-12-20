import SolitonClassification.Limits.NormalizedStep

/-! # Iterate from an arbitrary terminal moment, uniformly in the orbit period -/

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

theorem iterate {J : ℝ} (q : s.Bounded J) (k : ℕ) {n : ℕ} (nn : 1≤n)
    (a : ((n:ℝ)+k)*step J≤r) :
    s.Normal J n ((1/2:ℝ)^k+8194* |b|) := by
  have u := q.large
  have i := step_pos u
  induction k generalizing n with
  | zero =>
    apply Frame.Dom.weaken (q.raw n) le_rfl
    exact le_mul_of_one_le_right (by positivity) (by rw [pow_zero];linarith [abs_nonneg b])
  | succ k ih =>
    push_cast at a
    have t := ih (n:=n+1) (by omega) (by push_cast;convert a using 2;ring)
    have v : (n+1:ℝ)*step J≤r := by
      nlinarith only [a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) i.le]
    have e := s.contract q nn (by positivity) v t
    rw [pow_succ,show (1/2:ℝ)^k*(1/2)+8194* |b|=
      ((1/2:ℝ)^k+8194* |b|)/2+4097* |b| by ring]
    exact e

def opening (J : ℝ) := 513*fastCost*J^2/(2*γ)

theorem opening_pos {J : ℝ} (u : 1≤J) : 0 < opening J := by
  have := fastCost_pos
  have := γ_pos
  unfold opening;positivity

theorem absorb_bound {J A : ℝ} (q : s.Bounded J) (v : 0≤A) (h : s.Normal J 1 A) :
    r* |b| ≤ opening J*(A+ |b|) := by
  have u := q.large
  have p := s.rp
  have j := fastCost_pos
  have g := γ_pos
  have z := s.oscillation (n:=0) (by positivity) (by positivity) h (q.tilt 1)
  have t := s.start (by positivity) (by positivity) z (q.tilt 1)
  norm_num only [Nat.cast_zero,zero_add,mul_one,Nat.reduceAdd] at t
  have y := (le_div_iff₀ p).mp (show 2*γ* |b|≤
      (512*(fastCost*(J^2*A+J^2* |b|))+fastCost*(J^2* |b|))/r by
    rwa [add_div,mul_div_assoc])
  rw [opening,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [y,show 0≤fastCost*J^2*A by positivity]

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.iterate
#print axioms ClosedSimilarity.Limits.Exponential.Laws.absorb_bound
