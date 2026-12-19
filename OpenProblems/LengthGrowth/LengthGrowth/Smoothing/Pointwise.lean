import LengthGrowth.Smoothing.Interpolation

/-! # Pointwise interpolation with the half-order loss -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


namespace Scale
variable {g : PeriodicRegularPosition} {m : ℕ} {B H : ℝ} (s : Scale g m B H)
include s

theorem bp : 0<B := zero_lt_one.trans_le s.b
theorem hp : 0<H := zero_lt_one.trans_le s.h

theorem cross (i : ℕ) (hi : i<m) :
    (∫ y in (0:ℝ)..1,|K g i y| * |K g (i+1) y|) ≤ B*H^(4*i+2) := by
  have a := s.bp
  have b := s.hp
  apply le_of_sq_le_sq _ (by positivity)
  have q := abs_cs (K_c g i) (K_c g (i+1))
  refine q.trans ((mul_le_mul (s.lower i hi.le) (s.lower _ hi)
    (A_nonneg g (i+1)) (by positivity)).trans_eq ?_)
  rw [mul_pow,←pow_mul,show (4*i+2)*2=4*i+4*(i+1) by omega,pow_add H (4*i) (4*(i+1)),sq]
  exact mul_mul_mul_comm _ _ _ _

theorem point (i : ℕ) (hi : i<m) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |K g i x| ≤ 2*B*H^(2*i+1) := by
  have a := s.bp
  have b := s.hp
  have k : A g i ≤ B*H^(4*i+2) := (s.lower i hi.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.h (by omega)) a.le)
  have j := sq_oscillation (K_d g i) (K_c g (i+1)) hx
  have z := j.trans (add_le_add k
    (mul_le_mul_of_nonneg_left (s.cross i hi) (by norm_num : (0:ℝ)≤2)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,←pow_mul,show (2*i+1)*2=4*i+2 by omega]
  refine z.trans ?_
  have c : B+2*B ≤ (2*B)^2 := by nlinarith only [s.b,sq_nonneg (B-1)]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg b.le (4*i+2))]

end Scale

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Scale.point
