import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
namespace ClosedSimilarity.ComplexStress

abbrev State := Fin 4 → ℂ

/-- The curvature, its first derivative, and the two stress components. -/
def field (a b : ℂ) (Y : State) : State :=
  ![Y 1, Y 2 - (Y 0)^3 / 2, Y 0 * Y 3 - b, a - Y 0 * Y 2]

@[simp] theorem field_zero (a b : ℂ) (Y : State) : field a b Y 0=Y 1 := rfl
@[simp] theorem field_one (a b : ℂ) (Y : State) : field a b Y 1=Y 2-(Y 0)^3/2 := rfl
@[simp] theorem field_two (a b : ℂ) (Y : State) : field a b Y 2=Y 0*Y 3-b := rfl
@[simp] theorem field_three (a b : ℂ) (Y : State) : field a b Y 3=a-Y 0*Y 2 := rfl

end ClosedSimilarity.ComplexStress
