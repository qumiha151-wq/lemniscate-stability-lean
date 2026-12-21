import LengthGrowth.TwoEnds.DoubleAngle

/-! # All arclength derivatives across both seams with the correct four-period speed -/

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

def Kjet (r : ℕ) (t : ℝ) := twin r (M.jet r t)

@[simp] theorem Kjet_zero : M.Kjet 0 = M.K := by
  funext t
  rw [Kjet,K,jet_zero]

theorem Regular.stride (k : M.Regular) : Continuous M.stride := k.width.div_const _

theorem Regular.stride_pos (k : M.Regular) (t : ℝ) : 0 < M.stride t := half_pos (k.positive t)

theorem Solution.Kjet_d (h : M.Solution) (ht : 0 < t) (r : ℕ) (z : ℝ) :
    HasDerivAt (M.Kjet r t) (M.stride t*M.Kjet (r+1) t z) z := by
  have p (o : Odd (r+1)) :
      M.width t * M.jet (r+1) t 0 = 0 ∧ M.width t * M.jet (r+1) t 1 = 0 := by
    obtain ⟨i,j⟩ := h.odd M ht o
    simp [i,j]
  apply (twin_derivative (r := r) (fun _ hy => h.derive M ht r hy)
    (fun o => h.odd M ht o) p z).congr_deriv
  obtain ⟨u,σ,c⟩ := cell z
  rw [c.fold,Kjet,c.fold,stride]
  ring

theorem Solution.K_deriv (h : M.Solution) (ht : 0 < t) (r : ℕ) :
    iteratedDeriv r (M.K t) = fun z => M.stride t^r * M.Kjet r t z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [((h.Kjet_d M ht r z).const_mul (M.stride t^r)).deriv,pow_succ,mul_assoc]

theorem Solution.K_smooth (h : M.Solution) (ht : 0 < t) : ContDiff ℝ ∞ (M.K t) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞))
  intro r _
  rw [h.K_deriv M ht r]
  exact fun z => ((h.Kjet_d M ht r z).const_mul (M.stride t^r)).differentiableAt

theorem Aligned.lift_smooth (h : M.Aligned j) (ht : 0 < t) :
    ContDiff ℝ ∞ (M.lift j t) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (h.lift_d M ht.le z).differentiableAt,?_⟩
  rw [show deriv (M.lift j t) = fun z => M.stride t * M.K t z from
    funext fun z => (h.lift_d M ht.le z).deriv]
  exact contDiff_const.mul (h.toSolution.K_smooth M ht)

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.K_deriv
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Aligned.lift_smooth
