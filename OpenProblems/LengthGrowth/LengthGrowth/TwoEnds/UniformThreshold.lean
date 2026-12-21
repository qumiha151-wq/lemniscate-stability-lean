import LengthGrowth.TwoEnds.MaterialGrowth

/-! # A common choice of initial length for uniform curvature and slope accuracy -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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

namespace Gauge

structure Accurate (R w η C : ℝ) : Prop where
  large : 1792 ≤ R
  slow : η ≤ w / 64
  small : C * sizeAt R ≤ 1/1000

theorem eventually_accurate (c : 1 ≤ C) (w₀ : 0 < w) (e : η < w/1024) :
    ∀ᶠ R : ℝ in atTop, Accurate R w η C := by
  filter_upwards [eventually_ge_atTop (1792:ℝ),absorb_power C 1
    (by norm_num : (0:ℝ) < 1/1000)] with R h v
  refine ⟨h,by linarith,?_⟩
  rw [sizeAt,← mul_assoc]
  rw [pow_one] at v
  have k : sqrt R ≤ R := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (zero_le_one.trans c))
    (radius_pos R).le).trans v

namespace Strip
variable (S : Strip a η C)

theorem long_enough (b : Accurate S.R a.w η C) (t : ℝ) : 896 ≤ S.len t :=
  (show 896 ≤ S.l by linarith [b.large,S.start.1]).trans (length_min S.speed.le _ t)

theorem low_small (b : Accurate S.R a.w η C) (hx : S.In x) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (S.len t)) (i : Fin 2) :
    |S.P.low x i t s| ≤ exp (-η*t) * (1/500) := by
  refine (S.P.low_le S.initial S.speed.le x i ht hs).trans
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have hc := zero_le_one.trans S.cost
  have j := mul_le_mul_of_nonneg_left (show ‖x‖ ≤ radius S.R from hx)
    (show 0 ≤ C*sqrt S.R by positivity)
  have v := b.small
  rw [sizeAt,← mul_assoc] at v
  linarith

theorem tail_small (b : Accurate S.R a.w η C) (ht : 0 ≤ t) (hs : S.len t/8 ≤ s) :
    |a.k s - 1| ≤ 2/10^10 * exp (-η*t) := by
  have e := S.long_enough b t
  have i : 112 ≤ s := by linarith
  have h : |a.k s - 1| ≤ (2/10^10) * exp (-(s-112)/8) :=
    (Tail.coord4 _ 0).trans (S.front.decay s i)
  apply h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  rw [len,lengthAt,max_eq_left ht] at hs
  nlinarith [b.large,S.start.1,mul_le_mul_of_nonneg_right b.slow ht]

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.eventually_accurate
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.tail_small
