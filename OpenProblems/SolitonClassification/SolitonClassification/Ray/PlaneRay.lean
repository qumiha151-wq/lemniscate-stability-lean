import SolitonClassification.Ray.LongArc

/-! # Unit directions and angular displacement in the complex plane -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def unitDir (t : ℝ) := Complex.exp (t * Complex.I)

@[simp] theorem unit_norm (t : ℝ) : ‖unitDir t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem dunit (t : ℝ) : HasDerivAt unitDir (unitDir t * Complex.I) t := by
  apply ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.congr_deriv
  simp [unitDir]

theorem unit_dist (a b : ℝ) : ‖unitDir a - unitDir b‖ ≤ |a-b| := by
  have h (t s : ℝ) (p : t ≤ s) : ‖unitDir s - unitDir t‖ ≤ s-t := by
    have w := norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := s)
      (f' := fun u => unitDir u * Complex.I) (C := 1)
      (fun u _ => (dunit u).hasDerivWithinAt)
      (fun u _ => by simp) s (right_mem_Icc.mpr p)
    simpa using w
  rcases le_total b a with p | p
  · exact (h _ _ p).trans (le_abs_self _)
  · rw [norm_sub_rev,abs_sub_comm]
    exact (h _ _ p).trans (le_abs_self _)

namespace Shot

variable (x : Shot)
def T (s : ℝ) := unitDir (x.θ s)
def X (s : ℝ) := ((x.G s : ℂ) - x.F s * Complex.I) * x.T s
def S (s : ℝ) := ((x.k s : ℂ)^2/2 + x.v s * Complex.I) * x.T s

@[simp] theorem norm_T (s : ℝ) : ‖x.T s‖ = 1 := unit_norm _

theorem dT (s : ℝ) : HasDerivAt x.T (x.k s * Complex.I * x.T s) s := by
  apply ((dunit _).scomp s (x.turn s)).congr_deriv
  rw [Complex.real_smul,T]
  ring

theorem dX (s : ℝ) : HasDerivAt x.X (x.T s) s := by
  apply ((((x.dG s).ofReal_comp).sub ((x.dF s).ofReal_comp.mul_const Complex.I)).mul
    (x.dT s)).congr_deriv
  simp only [Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
  linear_combination -(x.k s:ℂ)*x.F s*x.T s * Complex.I_sq

theorem dS (s : ℝ) : HasDerivAt x.S (x.F s * Complex.I * x.T s) s := by
  apply (((((x.dk s).ofReal_comp.pow 2).div_const 2).add
    ((x.dv s).ofReal_comp.mul_const Complex.I)).mul (x.dT s)).congr_deriv
  simp [Complex.ofReal_sub,Pi.pow_apply]
  linear_combination (x.k s:ℂ)*x.v s*x.T s * Complex.I_sq

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.unit_dist
#print axioms ClosedSimilarity.Limits.Ray.Shot.dX
#print axioms ClosedSimilarity.Limits.Ray.Shot.dS
