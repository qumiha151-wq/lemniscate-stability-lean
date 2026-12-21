import LengthGrowth.TwoEnds.SignedSpin

/-! # Arclength primitives from a fixed left tangent -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

def X (t z : ℝ) := ∫ y in (0:ℝ)..z, M.width t * cos (M.angle t y)

def dX (t z : ℝ) :=
  M.bendForce t z * sin (M.angle t z) + M.B t z * cos (M.angle t z) - M.X t z / 2

@[simp] theorem X_origin (t : ℝ) : M.X t 0 = 0 := by simp [X]

theorem Regular.cos_row (k : M.Regular) :
    Continuous (fun p : ℝ × ℝ => M.width p.1 * cos (M.angle p.1 p.2)) :=
  (k.width.comp continuous_fst).mul (Real.continuous_cos.comp (k.angle_cont M))

theorem Regular.X_cont (k : M.Regular) : Continuous (Function.uncurry M.X) :=
  moving_integral (f := fun t y => M.width t * cos (M.angle t y)) (k.cos_row M)

theorem Regular.spatial_X (k : M.Regular) (t z : ℝ) :
    HasDerivAt (M.X t) (M.width t*cos (M.angle t z)) z := by
  have c : Continuous (fun y => M.width t*cos (M.angle t y)) :=
    continuous_const.mul (Real.continuous_cos.comp ((k.angle_cont M).uncurry_left t))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) z)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

def Y (t z : ℝ) := ∫ y in (0:ℝ)..z, M.width t * sin (M.angle t y)

def dY (t z : ℝ) :=
  -M.bendForce t z * cos (M.angle t z) + M.B t z * sin (M.angle t z) - M.Y t z / 2

@[simp] theorem Y_origin (t : ℝ) : M.Y t 0 = 0 := by simp [Y]

theorem Regular.sin_row (k : M.Regular) :
    Continuous (fun p : ℝ × ℝ => M.width p.1 * sin (M.angle p.1 p.2)) :=
  (k.width.comp continuous_fst).mul (Real.continuous_sin.comp (k.angle_cont M))

theorem Regular.Y_cont (k : M.Regular) : Continuous (Function.uncurry M.Y) :=
  moving_integral (f := fun t y => M.width t * sin (M.angle t y)) (k.sin_row M)

theorem Regular.spatial_Y (k : M.Regular) (t z : ℝ) :
    HasDerivAt (M.Y t) (M.width t*sin (M.angle t z)) z := by
  have c : Continuous (fun y => M.width t*sin (M.angle t y)) :=
    continuous_const.mul (Real.continuous_sin.comp ((k.angle_cont M).uncurry_left t))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) z)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.spatial_X
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.spatial_Y
