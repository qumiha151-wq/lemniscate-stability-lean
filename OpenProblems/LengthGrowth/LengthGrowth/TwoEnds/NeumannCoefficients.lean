import LengthGrowth.TwoEnds.CoordinateIntegral

/-! # Cosine and sine coefficients of low order curvature data on a fixed interval -/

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


def cosMode (ξ : ℝ) (u : ℝ → ℝ) := ∫ z in Ioc (0:ℝ) 1, u z * cos (ξ*z)
def sinMode (ξ : ℝ) (u : ℝ → ℝ) := ∫ z in Ioc (0:ℝ) 1, u z * sin (ξ*z)

structure Data where
  width : ℝ → ℝ
  V : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ

namespace Data
variable (M : Data)

def mode (ξ t : ℝ) := cosMode ξ (M.V t)

def integrand (ξ t z : ℝ) :=
  Green.low (ξ/M.width t) (M.V t z) (M.P t z) (M.B t z) (cos (ξ*z)) (sin (ξ*z))

def rate (ξ t : ℝ) := ∫ z in Ioc (0:ℝ) 1, M.integrand ξ t z

def lower (t z : ℝ) :=
  2 * M.V t z * M.P t z^2 - 1/2 * M.V t z^5 + 1/2 * M.V t z + M.B t z * M.P t z

def upper (t z : ℝ) := -5/2 * (M.width t)⁻¹ * M.V t z^2 * M.P t z

def force (ξ t : ℝ) := cosMode ξ (M.lower t) + ξ * sinMode ξ (M.upper t)

structure Regular : Prop where
  width : Continuous M.width
  positive : ∀ t, 0 < M.width t
  curvature : Continuous (Function.uncurry M.V)
  slope : Continuous (Function.uncurry M.P)
  transport : Continuous (Function.uncurry M.B)

theorem Regular.integrand (k : M.Regular) (ξ t : ℝ) : Continuous (M.integrand ξ t) := by
  have h := k.curvature.uncurry_left t
  have p := k.slope.uncurry_left t
  have b := k.transport.uncurry_left t
  have j := (continuous_const (y := ξ)).mul (continuous_id' (X := ℝ))
  exact (((((((continuous_const.mul h).add
    ((continuous_const.mul h).mul (p.pow 2))).sub
      (continuous_const.mul (h.pow 5))).add (continuous_const.mul h)).add
        (b.mul p)).mul (Real.continuous_cos.comp j)).sub
          (((continuous_const.mul (h.pow 2)).mul p).mul (Real.continuous_sin.comp j)))

theorem Regular.lower (k : M.Regular) : Continuous (Function.uncurry M.lower) := by
  have h := k.curvature
  have p := k.slope
  exact ((((continuous_const.mul h).mul (p.pow 2)).sub (continuous_const.mul (h.pow 5))).add
    (continuous_const.mul h)).add (k.transport.mul p)

theorem Regular.upper (k : M.Regular) : Continuous (Function.uncurry M.upper) :=
  ((continuous_const.mul ((k.width.inv₀ (fun t => (k.positive t).ne')).comp continuous_fst)).mul
    (k.curvature.pow 2)).mul k.slope

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.integrand
