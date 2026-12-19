import SolitonClassification.Limits.ScaledProfile
import SolitonClassification.Limits.SlowCompact

/-! # Uniform size estimates for both geometric normalizations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def scaleBound : ℝ := 1+10^128
def radiusBound : ℝ := 1+scaleBound/lower
def universal : ℝ := scaleBound*radiusBound

theorem scale_large : 1≤scaleBound := by unfold scaleBound;norm_num
theorem radius_large : 1≤radiusBound := by
  have := lower_pos;have := scale_large;unfold radiusBound
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith))
theorem universal_large : 1≤universal := one_le_mul_of_one_le_of_one_le scale_large radius_large

theorem generator_bound : ‖p.D‖≤scaleBound := by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p.ap]
  exact add_le_add p.a_le (p.pitch.trans (mul_le_of_le_one_right (by positivity) p.a_le))

theorem radius_estimate (s : ℝ) : lower*‖p.X s‖^2 ≤ scaleBound*p.H := by
  obtain ⟨u,t,r,_,v,_⟩ := centered p.c p.law
  have q := (mul_le_mul_of_nonneg_left (r s) (mul_pos lower_pos p.ap).le).trans
    (v.trans (p.peak t))
  have e : ‖p.X s‖^2=squareRadius p.c 0 0 s := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [X,ClosedUnitFrenetCurve.lowBendingCurve,Complex.normSq_add_mul_I,squareRadius]
  have i : 1≤scaleBound*p.a := by unfold scaleBound;nlinarith [p.pitch,p.lower_a]
  have j : 0≤lower*‖p.X s‖^2 := mul_nonneg lower_pos.le (sq_nonneg _)
  calc
    _ ≤ scaleBound*p.a*(lower*‖p.X s‖^2) := le_mul_of_one_le_left j i
    _ = scaleBound*(lower*p.a*squareRadius p.c 0 0 s) := by rw [e];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q (zero_le_one.trans scale_large)

theorem position_bound (t : ℝ) : ‖p.slow.Y t‖ ≤ radiusBound := by
  have j : ‖p.slow.Y t‖^2 ≤ scaleBound/lower := by
    change ‖p.X (p.arcAt t)/p.A‖^2≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.Ap,div_pow,p.A_sq,
      div_le_div_iff₀ p.Hp lower_pos,mul_comm]
    exact p.radius_estimate _
  unfold radiusBound
  nlinarith [sq_nonneg (‖p.slow.Y t‖-1)]

theorem sized : Sized universal p.slow := by
  refine ⟨fun t => (p.position_bound t).trans
    (le_mul_of_one_le_left (zero_le_one.trans radius_large) scale_large),fun t => ?_,
    fun t => (p.slow_unit t).trans universal_large⟩
  exact (p.slow.F_bound t).trans (mul_le_mul p.generator_bound (p.position_bound t)
    (norm_nonneg _) (zero_le_one.trans scale_large))

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.sized
