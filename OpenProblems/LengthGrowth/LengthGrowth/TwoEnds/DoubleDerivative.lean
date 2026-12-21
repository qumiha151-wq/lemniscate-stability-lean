import LengthGrowth.TwoEnds.DoubleCell

/-! # Reflection commutes with one spatial derivative after a parity change -/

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


variable {z u σ : ℝ}

theorem twin_derivative {r : ℕ} {f g : ℝ → ℝ}
    (j : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g y) (Icc 0 1) y)
    (p : Odd r → f 0 = 0 ∧ f 1 = 0) (q : Odd (r+1) → g 0 = 0 ∧ g 1 = 0) (z : ℝ) :
    HasDerivAt (twin r f) (twin (r+1) g z/2) z := by
  have h := arcFold_deriv (n := r) j (fun o => (p o).1) (fun o => (p o).2)
    (fun o => (q o).1) (fun o => (q o).2) (z/2)
  apply (h.comp z ((hasDerivAt_id' z).div_const 2)).congr_deriv
  rw [twin]
  ring

theorem twin_even_d {f g : ℝ → ℝ}
    (j : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g y) (Icc 0 1) y)
    (q : g 0 = 0 ∧ g 1 = 0) (h : Cell z u σ) :
    HasDerivAt (twin 0 f) (σ*g u/2) z := by
  rw [← h.odd]
  exact twin_derivative j (by simp) (fun _ => q) z

theorem twin_odd_d {f g : ℝ → ℝ}
    (j : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g y) (Icc 0 1) y)
    (p : f 0 = 0 ∧ f 1 = 0) (h : Cell z u σ) :
    HasDerivAt (twin 1 f) (g u/2) z := by
  have e := twin_derivative (r := 1) j (fun _ => p) (by simp) z
  rwa [h.fold,show 1+1 = (2:ℕ) by rfl,h.sq,one_mul] at e

end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.twin_derivative
