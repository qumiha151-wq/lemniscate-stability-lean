import LengthGrowth.TwoEnds.IntegralError

/-! # Integrate both reflected halves of a period with independent observables -/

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


theorem twin_back {z : ℝ} {f : ℝ → ℝ} {r : ℕ} (p : Odd r → f 0 = 0 ∧ f 1 = 0)
    (i : z ∈ Icc (2:ℝ) 4) : twin r f z = (-1:ℝ)^r * f ((4-z)/2) := by
  rw [twin,arcFold_upper (fun h => (p h).1) (fun h => (p h).2)
    (show z/2 ∈ Icc (1:ℝ) 2 from ⟨by linarith [i.1],by linarith [i.2]⟩),
    show (4-z)/2 = 2-z/2 by ring]

theorem twin_integral {f g h : ℝ → ℝ} (c : Continuous f)
    (p : ∀ z ∈ Icc (0:ℝ) 2, f z = g (z/2))
    (q : ∀ z ∈ Icc (2:ℝ) 4, f z = h ((4-z)/2)) :
    (∫ z in (0:ℝ)..4, f z) =
      2 * ((∫ y in (0:ℝ)..1, g y) + ∫ y in (0:ℝ)..1, h y) := by
  have a : EqOn f (fun z => g (z/2)) (uIcc (0:ℝ) 2) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact fun _ => p _
  have b : EqOn f (fun z => h ((4-z)/2)) (uIcc (2:ℝ) 4) := by
    rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)]
    exact fun _ => q _
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 2)
    (c.intervalIntegrable 2 4),intervalIntegral.integral_congr a,intervalIntegral.integral_congr b,
    intervalIntegral.integral_comp_sub_left (fun z => h (z/2)) 4,
    intervalIntegral.integral_comp_div g (two_ne_zero' ℝ),
    intervalIntegral.integral_comp_div h (two_ne_zero' ℝ)]
  norm_num [smul_eq_mul,mul_add]

namespace Data
variable (M : Data)

theorem Solution.K_integral (h : M.Solution) (ht : 0 < t) :
    (∫ z in (0:ℝ)..4, (M.K t z)^2) = 4 * ∫ z in (0:ℝ)..1, (M.V t z)^2 := by
  have e := twin_integral (f := fun z => (M.K t z)^2)
    (g := fun z => (M.V t z)^2) (h := fun z => (M.V t z)^2) ((h.K_smooth M ht).continuous.pow 2)
    (fun _ i => congrArg (· ^ 2) (twin_first 0 (M.V t) i))
    (fun _ i => by rw [K,twin_back (by simp) i,pow_zero,one_mul])
  rw [e]
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.twin_integral
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.K_integral
