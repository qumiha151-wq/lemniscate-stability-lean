import LengthGrowth.TwoEnds.TwinIntegrals

/-! # The physical bending energy equals the full single-arc square integral after dilation -/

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

variable {Z : ℝ → ℝ → ℝ}

open LengthGrowth.Winding

theorem Transported.bending (h : M.Transported j Z) (ht : 0 ≤ t) :
    loopScale t * Inflections.bending (M.mkappa Z t) (M.mv Z t) =
      M.width (loopClock t) * ∫ z in (0:ℝ)..1, M.V (loopClock t) z ^2 := by
  let τ := loopClock t
  let f := M.K τ
  have i : 0 < τ := loopClock_pos ht
  have p := loopScale_pos t
  have c : Continuous f := (h.toSolution.K_smooth M i).continuous
  have v : Function.Periodic (fun z => (f z)^2) 4 :=
    (twin_period 0 (M.V τ)).comp (fun x => x^2)
  have s := substitute v (c.pow 2) (labels_change h.labels ht)
  have w (u) : (M.mkappa Z t u)^2 * M.mv Z t u =
      (M.stride τ/loopScale t)*((f (pureZ Z t u))^2*deriv (pureZ Z t) u) := by
    change ((loopScale t)⁻¹ * f (pureZ Z t u))^2 *
      (loopScale t*M.stride τ*deriv (pureZ Z t) u) = _
    field_simp
  unfold Inflections.bending
  simp_rw [w]
  have e : (∫ z in (0:ℝ)..4, (f z)^2) = 4 * ∫ z in (0:ℝ)..1, (M.V τ z)^2 :=
    h.toSolution.K_integral M i
  rw [intervalIntegral.integral_const_mul,s,e]
  change _ = M.width τ * ∫ z in (0:ℝ)..1, (M.V τ z)^2
  unfold stride
  field_simp
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.bending
