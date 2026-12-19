import SolitonClassification.Limits.ArcClock

/-! # The exact rotation accumulated by the stress direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def psi (t : ℝ) := r.e*cumulative (twist r.z) t
def basis (t : ℝ) := spin (r.psi t)
def turn := angle r.e r.z

theorem psi_d (t : ℝ) : HasDerivAt r.psi (r.e*twist r.z t) t :=
  (cumulative_d (at_c (spinRate r.z)) t).const_mul _

theorem basis_d (t : ℝ) : HasDerivAt r.basis
    (r.basis t*((r.e*twist r.z t:ℝ):ℂ)*Complex.I) t := by
  apply (((r.psi_d t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  rw [←mul_assoc]
  rfl

theorem basis_unit (t : ℝ) : ‖r.basis t‖=1 := spin_unit _

theorem psi_zero : r.psi 0=0 := by simp [psi,cumulative]

theorem psi_step (t : ℝ) : r.psi (t+cycle)=r.psi t+r.turn := by
  rw [psi,psi,twist,integral_shift,turn,angle,mul_add]

theorem basis_step (t : ℝ) : r.basis (t+cycle)=spin r.turn*r.basis t := by
  rw [basis,basis,r.psi_step,spin_add,mul_comm]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.basis_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.psi_step
