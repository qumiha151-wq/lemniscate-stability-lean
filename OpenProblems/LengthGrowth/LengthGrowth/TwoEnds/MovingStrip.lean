import LengthGrowth.TwoEnds.PrimitiveBounds

/-! # Uniform parameters for the nonlinear estimates on one moving arm -/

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

def sizeAt (R : ℝ) := sqrt R * radius R

structure Strip (a : Profile) (η C : ℝ) where
  R : ℝ
  l : ℝ
  P : Wing l a.w η (C * sqrt R)
  front : Matching.Front a
  weight : 0 < η
  cost : 1 ≤ C
  long : 2 ≤ R
  start : l ∈ Icc (R/2) (2*R)
  small : sizeAt R ≤ 1
  shift : (sqrt η)⁻¹ * (C * sizeAt R) * Join.bound ≤ 1/2

namespace Strip
variable (S : Strip a η C)

def len (t : ℝ) := lengthAt S.l a.w t
def In (x : Sources) := ‖x‖ ≤ radius S.R
def ratio (x y : Sources) := ‖x-y‖ / radius S.R

theorem pos : 0 < S.R := by linarith [S.long]
theorem initial : 1 ≤ S.l := by linarith [S.long,S.start.1]
theorem speed (S : Strip a η C) : 0 < a.w := by linarith [S.front.freq.1]
theorem length (t : ℝ) : 1 ≤ S.len t :=
  S.initial.trans (length_min S.speed.le _ _)
theorem len_cont : Continuous S.len := length_cont _ _
theorem nonneg (x y : Sources) : 0 ≤ S.ratio x y :=
  div_nonneg (norm_nonneg _) (radius_pos _).le
theorem scale (x y : Sources) : sizeAt S.R * S.ratio x y = sqrt S.R * ‖x-y‖ := by
  rw [sizeAt,ratio,mul_assoc,mul_div_cancel₀ _ (radius_pos _).ne']

theorem move (hx : S.In x) (t : ℝ) :
    |S.P.move x t| * Join.bound ≤ 1/2 := by
  have c := zero_le_one.trans S.cost
  have e : C * sqrt S.R * ‖x‖ ≤ C * sizeAt S.R := by
    rw [sizeAt,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  exact (mul_le_mul_of_nonneg_right
    ((S.P.move_le S.weight x t).trans (mul_le_mul_of_nonneg_left e (by positivity)))
    bound_nonneg).trans S.shift

theorem jacobian (hx : S.In x) (t s : ℝ) : 1/2 ≤ jac (S.len t) (S.P.move x t) s :=
  Chart.positive (S.length t) (S.move hx t) s

end Strip

theorem eventual_strip (η : ℝ) (C : ℝ) (c : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ sizeAt R ≤ 1 ∧
      (sqrt η)⁻¹ * (C * sizeAt R) * Join.bound ≤ 1/2 := by
  have y := absorb_power ((sqrt η)⁻¹*C*Join.bound) 1 (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (2:ℝ),y,absorb_power 1 1 zero_lt_one] with R h j i
  have e : sizeAt R ≤ R * radius R :=
    mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) (radius_pos _).le
  simp only [one_mul,pow_one] at i j
  refine ⟨h,e.trans i,?_⟩
  have v := zero_le_one.trans c
  have z := bound_nonneg
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e v) (inv_nonneg.mpr (sqrt_nonneg η))) z).trans
      ((le_of_eq (by ring)).trans j)

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.jacobian
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.eventual_strip
