import SolitonClassification.Limits.OrderCancellation

/-! # Exact transport of the corrected complex square for a variable clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc) {ε t m a b : ℝ} (s : p.Follows ε t m a b)

def remainder (t : ℝ) := spin (2*p.ψ t)*
  ((p.sample secondRe t:ℂ)+(p.sample secondIm t:ℂ)*Complex.I)

def forcing (ε a b t : ℝ) := spin (2*p.ψ t)*
  ((p.errorRe ε a b t:ℂ)+(p.errorIm ε a b t:ℂ)*Complex.I)

include s

theorem spin_d : HasDerivAt (fun t => spin (2*p.ψ t))
    ((m:ℂ)*p.sample B₂ t*Complex.I*spin (2*p.ψ t)) t := by
  apply ((((s.dψ.const_mul 2).ofReal_comp).mul_const Complex.I).cexp).congr_deriv
  simp only [spin]
  push_cast
  ring

theorem rotated :
    HasDerivAt (p.argument ε)
      ((m:ℂ)*spin (2*p.ψ t)*((p.speedRe ε a b t:ℂ)+(p.speedIm ε a b t:ℂ)*Complex.I)) t := by
  apply ((p.spin_d s).mul
    ((p.re_d s).ofReal_comp.add ((p.im_d s).ofReal_comp.mul_const Complex.I))).congr_deriv
  simp only [Pi.add_apply,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg]
  linear_combination (m:ℂ)*p.sample B₂ t*spin (2*p.ψ t)*p.partIm ε t*Complex.I_sq

theorem identity :
    HasDerivAt (p.argument ε)
      ((m:ℂ)*(((ε^2/p.w t:ℝ):ℂ)*p.remainder t+p.forcing ε a b t)) t := by
  apply (p.rotated s).congr_deriv
  rw [remainder,forcing,speedRe,speedIm]
  push_cast
  ring

theorem unforced (i : a=0) (j : b=0) :
    HasDerivAt (p.argument ε) (((m*ε^2/p.w t:ℝ):ℂ)*p.remainder t) t := by
  apply (p.identity s).congr_deriv
  simp [forcing,i,j,errorRe,errorIm,change]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.identity
#print axioms ClosedSimilarity.Limits.Selected.Arc.unforced
