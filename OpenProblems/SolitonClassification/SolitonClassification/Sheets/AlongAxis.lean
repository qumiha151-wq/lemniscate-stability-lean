import SolitonClassification.Sheets.CoefficientSign

/-! # Real longitudinal coordinate in the initially aligned frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def longitudinalAt (α : ℝ) (z : Frame) :=
  √z.1.2*(z.1.1.1*cos (z.2-α)-z.1.1.2*sin (z.2-α))

theorem along_eq (α : ℝ) (z : Frame) :
    longitudinalAt α z=(spin (-α)*draw z).re := by
  have k : spin (-α)*draw z=
      ((z.1.1.1:ℂ)+(z.1.1.2:ℂ)*Complex.I)*↑(√z.1.2:ℝ)*spin (z.2-α) := by
    rw [draw,sub_eq_add_neg,spin_add]
    ring
  rw [k,spin_eq,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  simp [longitudinalAt,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem along_smooth (α : ℝ) {z : Frame} (i : 0<z.1.2) :
    ContDiffAt ℝ ∞ (longitudinalAt α) z := by
  unfold longitudinalAt
  have j : z.1.2≠0 := i.ne'
  fun_prop

theorem draw_smooth {z : Frame} (i : 0<z.1.2) :
    ContDiffAt ℝ ∞ draw z := by
  change ContDiffAt ℝ ∞ (fun p : Frame =>
    (Complex.ofRealCLM p.1.1.1+Complex.ofRealCLM p.1.1.2*Complex.I)*
    Complex.ofRealCLM (√p.1.2)*Complex.exp (Complex.ofRealCLM p.2*Complex.I)) z
  have j : z.1.2≠0 := i.ne'
  fun_prop
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.along_smooth
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.draw_smooth
