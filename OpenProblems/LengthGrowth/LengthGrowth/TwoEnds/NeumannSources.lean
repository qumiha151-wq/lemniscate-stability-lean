import LengthGrowth.TwoEnds.NeumannParity

/-! # Parity and derivatives of the two sources entering the moment equation -/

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

theorem Solution.stripLower (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    Strip a T n false false M.lower := by
  have p := h.stripP M ha v
  have b := h.stripB M ha v
  have f := v.down
  have f₁ := (f.scalar (continuous_const (y := (2:ℝ)))).mul p.square
  have f₂ := (f.square.square.mul f).scalar (continuous_const (y := (1/2:ℝ)))
  have f₃ := f.scalar (continuous_const (y := (1/2:ℝ)))
  apply (((f₁.sub f₂).add f₃).add (b.mul p)).congr
  intro t _ z _
  simp only [lower,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring

theorem Solution.stripUpper (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    Strip a T n true true M.upper := by
  have c : Continuous (fun t => -5/2 * (M.width t)⁻¹) :=
    continuous_const.mul (h.toRegular.width.inv₀ fun t => (h.positive t).ne')
  exact (v.down.square.scalar c).mul (h.stripP M ha v)

theorem single (u v y N : ℝ) (hN : 1 ≤ N) (hy : 0 ≤ y) (j : y ≤ 2*N) :
    (u+y*v)^2 ≤ N^2*(2*u^2 + 8*v^2) := by
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy j 2) (sq_nonneg v)
  have m := mul_le_mul_of_nonneg_right (one_le_pow₀ hN (n := 2)) (sq_nonneg u)
  nlinarith [sq_nonneg (u-y*v)]

theorem bound_sum (u v : ℕ → ℝ) {N : ℝ} (hn : 1 ≤ N) (I : Finset ℕ)
    (hj : ∀ i ∈ I, nu i ≤ 2*N) :
    (∑ i ∈ I, (u i + nu i * v i)^2) ≤
      N^2 * (2 * (∑ i ∈ I, (u i)^2) + 8 * (∑ i ∈ I, (v i)^2)) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    single (u i) (v i) (nu i) N hn (zero_le_one.trans (nu_ge i)) (hj i hi)

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.stripLower
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.stripUpper
