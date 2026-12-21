import LengthGrowth.TwoEnds.ChartEnds

/-! # Local algebra of the anchored primitive in a moving coordinate -/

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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

def potential (k v : ℝ) := 3*k^2 + 2*k*v + v^2/2

def squarePart (k v w j : ℝ) := j⁻¹ * w^2 - v^2 * potential k v * j

def stretchPart (v z : ℝ) := -2*z*v

def density (k p v w j : ℝ) := (p+w)^2*j⁻¹ + (1-(k+v)^4)*j/2

theorem split_density (k p v w z : ℝ) (sep : z = 0 ∨ k = 1 ∧ p = 0) :
    density k p v w (1+z) =
      (p^2 + (1-k^4)/2) + (2*p*w - 2*k^3*v) +
        squarePart k v w (1+z) + stretchPart v z := by
  unfold density squarePart potential stretchPart
  rcases sep with rfl|⟨rfl,rfl⟩
  · norm_num
    ring
  ring

def contact (k v w j : ℝ) := (1-j⁻¹)*(k+v)*w

theorem split_contact (k p v w z : ℝ) (sep : z = 0 ∨ k = 1 ∧ p = 0) :
    -(k+v)*((p+w)*(1+z)⁻¹) = -k*p + (-k*w-p*v) - v*w + contact k v w (1+z) := by
  unfold contact
  rcases sep with rfl|⟨rfl,rfl⟩
  · norm_num
    ring
  ring

def flux (K V W : ℝ → ℝ) (l b s : ℝ) :=
  -(K s+V s)*((deriv K s+W s)*(jac l b s)⁻¹) +
    (K 0+V 0)*(deriv K 0+W 0) +
    ∫ r in (0:ℝ)..s, density (K r) (deriv K r) (V r) (W r) (jac l b r)

def purePart (K V W : ℝ → ℝ) (l b s : ℝ) :=
  -V s*W s + V 0*W 0 +
    ∫ r in (0:ℝ)..s, squarePart (K r) (V r) (W r) (jac l b r)

def outerPart (K V W : ℝ → ℝ) (l b s : ℝ) :=
  contact (K s) (V s) (W s) (jac l b s) +
    ∫ r in (0:ℝ)..s, stretchPart (V r) (change 1 l b r)

def linearPart (K V W : ℝ → ℝ) (s : ℝ) :=
  -K s*W s + deriv K s * V s - deriv K 0*V 0 -
    2 * ∫ r in (0:ℝ)..s, (deriv (deriv K) r + K r^3) * V r

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.split_density
#print axioms LengthGrowth.TwoEnds.Motion.Chart.split_contact
