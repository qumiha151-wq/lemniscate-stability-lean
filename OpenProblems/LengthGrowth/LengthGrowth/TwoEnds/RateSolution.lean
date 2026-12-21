import LengthGrowth.TwoEnds.TriangularSolve

/-! # Actual length derivatives and convergence of both integrated displacements -/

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

namespace LinearSolve
variable (H₁ : LinearSolve a n R l m η C)

def offsets (x : Sources) (t : ℝ) := shiftBy η (H₁.S x).2 t

theorem positions (k : 0 < η) (x : Sources) : H₁.offsets x 0 = 0 ∧
    Continuous (H₁.offsets x) ∧
    (∀ t, AbsolutelyContinuousOnInterval (fun r => (H₁.offsets x r).1) 0 t ∧
      AbsolutelyContinuousOnInterval (fun r => (H₁.offsets x r).2) 0 t) ∧
    Tendsto (H₁.offsets x) atTop (𝓝 (limitOf η (H₁.S x).2)) :=
  ⟨shift_zero _ _,shift_cont k _,fun t =>
    ⟨position_absolute k _ t,position_absolute k _ t⟩,shift_limit k _⟩

theorem rate_bound (x : Sources) :
    ‖(H₁.S x).2‖ ≤ C * sqrt R * ‖x‖ :=
  (norm_snd_le _).trans (H₁.S.le_of_opNorm_le H₁.size x)

theorem position_size (k : 0 < η) (x : Sources) (t : ℝ) :
    ‖H₁.offsets x t‖ ≤ (sqrt η)⁻¹ * (C * sqrt R * ‖x‖) :=
  (shift_size k _ _).trans (mul_le_mul_of_nonneg_left (H₁.rate_bound x) (by positivity))

theorem position_close (k : 0 < η) (x y : Sources) (t : ℝ) :
    ‖H₁.offsets x t - H₁.offsets y t‖ ≤ (sqrt η)⁻¹ * (C * sqrt R * ‖x-y‖) := by
  refine (shift_difference k _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Prod.snd_sub,← map_sub]
  exact H₁.rate_bound _

theorem differential (h : Matching.Front a) (p : 1 ≤ l) (q : 1 ≤ m) (k : 0 < η)
    (x : Sources) : ∀ᵐ t ∂half, HasDerivAt (H₁.offsets x)
      (fade η t • traceSpeed x.2 t + velocities a (lengthAt l a.w t) (lengthAt m a.w t)
        (exp (-η*t) • H₁.J t x)) t := by
  filter_upwards [half_pos,shift_derivative k (H₁.S x).2,H₁.lengths x] with t ht d e
  rw [e,smul_add,physical_rates h p q ht.le] at d
  exact d

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.positions
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.position_size
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.position_close
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.differential
