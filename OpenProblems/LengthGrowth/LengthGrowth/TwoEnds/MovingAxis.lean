import LengthGrowth.TwoEnds.EndpointHeight

/-! # Persistence of a common reflection line from the two initial scalar conditions -/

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

variable {j : ℤ}

structure Aligned (j : ℤ) : Prop extends M.Solution where
  turn : ∀ t, 0 ≤ t → M.angle t 1 = j * π
  axis : ∀ t, 0 ≤ t → M.X t 1 = 0

theorem Solution.aligned (h : M.Solution) (i : M.angle 0 1 = j * π) (u : M.X 0 1 = 0) :
    M.Aligned j := by
  refine ⟨h,fun _ ht => (h.turn_preserved M ht).trans i,?_⟩
  intro t ht
  have s : sin (M.angle 0 1) = 0 := i ▸ Real.sin_int_mul_pi j
  have v := (h.horizontal_decay M s ht).trans u
  exact (mul_eq_zero.mp v).resolve_left (exp_pos _).ne'

theorem Aligned.boundary (h : M.Aligned j) (ht : 0 ≤ t) :
    M.X t 0 = 0 ∧ M.X t 1 = 0 ∧ sin (M.angle t 0) = 0 ∧ sin (M.angle t 1) = 0 := by
  simp [h.axis t ht,h.turn t ht,Real.sin_int_mul_pi]

theorem Aligned.velocity (h : M.Aligned j) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.X r z)
      (M.bendForce t z * sin (M.angle t z) + M.B t z * cos (M.angle t z) - M.X t z/2) t ∧
    HasDerivAt (fun r => M.height r z)
      (-M.bendForce t z * cos (M.angle t z) + M.B t z * sin (M.angle t z) - M.height t z/2) t :=
  ⟨h.toSolution.X_time M ht hz,h.toSolution.height_time M ht hz⟩

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.aligned
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.velocity
