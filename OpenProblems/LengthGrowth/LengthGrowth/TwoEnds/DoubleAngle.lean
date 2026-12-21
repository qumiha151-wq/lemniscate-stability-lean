import LengthGrowth.TwoEnds.DoubleDerivative

/-! # Subtract the linear turn before odd reflection and restore its lift afterwards -/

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

variable {j : ℤ} {u σ : ℝ}

def stride (t : ℝ) := M.width t / 2

def angleRest (j : ℤ) (t y : ℝ) := M.angle t y - j*π*y

def lift (j : ℤ) (t z : ℝ) := twin 1 (M.angleRest j t) z + j*π*(z/2)

theorem lift_shift (j : ℤ) (t z : ℝ) :
    M.lift j t (z+4) = M.lift j t z + j*(2*π) := by
  rw [lift,lift,twin_period _ _ z]
  ring

theorem lift_cell (j : ℤ) (t : ℝ) (h : Cell z u σ) :
    ∃ k : ℤ, M.lift j t z = σ*M.angle t u + k*(2*π) := by
  obtain ⟨m,q⟩ := h.shift
  refine ⟨j*m,?_⟩
  rw [lift,h.odd,q,angleRest,Int.cast_mul]
  ring

theorem tangent_cell (j : ℤ) (t : ℝ) (h : Cell z u σ) :
    cos (M.lift j t z) = cos (M.angle t u) ∧
    sin (M.lift j t z) = σ*sin (M.angle t u) := by
  obtain ⟨k,p⟩ := M.lift_cell j t h
  rw [p,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  rcases h.sign with rfl|rfl <;> simp

def K (t : ℝ) := twin 0 (M.V t)

theorem Aligned.lift_d (h : M.Aligned j) (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (M.lift j t) (M.stride t*M.K t z) z := by
  obtain ⟨u,σ,c⟩ := cell z
  have e (y : ℝ) (_ : y ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (M.angleRest j t) (M.width t*M.V t y-j*π*1) (Icc 0 1) y :=
    ((h.toRegular.dangle M t y).sub ((hasDerivAt_id' y).const_mul (j*π))).hasDerivWithinAt
  have p := twin_odd_d e (by simp [angleRest,h.turn t ht]) c
  apply (p.add (((hasDerivAt_id' z).div_const 2).const_mul (j*π))).congr_deriv
  rw [K,c.even,stride]
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.lift_shift
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.lift_d
