import SolitonClassification.Limits.ResonantCoefficient

/-! # Diagonalize the normalized variation without a size constraint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased
variable {q L : ℝ} {D : ℝ → State} (a : LinearPeriod (circle q) L D)
    (s : q^2=3*γ)
include a s

def bend (q : ℝ) (z : State) := Y z-q*Phased.W z/2
def size (q : ℝ) (z : State) := Y z+q*Phased.W z/2
def forward (q : ℝ) (z : State) := (X z:ℂ)+(bend q z:ℂ)*Complex.I
def backward (q : ℝ) (z : State) := (X z:ℂ)-(bend q z:ℂ)*Complex.I
def rotation (q t : ℝ) := spin (-rate q*t)

theorem component_x (t : ℝ) :
    HasDerivAt (fun t => X (D t)) (-rate q*bend q (D t)) t := by
  apply (left_d (a.matrix_d s t)).congr_deriv
  simp only [rate,bend,triple]
  linear_combination -Phased.W (D t)/3*s

theorem component_y (t : ℝ) :
    HasDerivAt (fun t => bend q (D t)) (rate q*X (D t)) t := by
  have k := right_d (a.matrix_d s t)
  apply ((left_d k).sub (((left_d (right_d k)).const_mul q).div_const 2)).congr_deriv
  simp only [rate,triple];ring

theorem size_d (t : ℝ) : HasDerivAt (fun t => size q (D t)) 0 t := by
  have k := right_d (a.matrix_d s t)
  apply ((left_d k).add (((left_d (right_d k)).const_mul q).div_const 2)).congr_deriv
  simp only [triple];ring

theorem forward_d (t : ℝ) : HasDerivAt (fun t => forward q (D t))
    (((rate q):ℂ)*Complex.I*forward q (D t)) t := by
  apply ((component_x a s t).ofReal_comp.add
    ((component_y a s t).ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [forward];push_cast
  linear_combination -(rate q:ℂ)*bend q (D t)*Complex.I_sq

theorem backward_d (t : ℝ) : HasDerivAt (fun t => backward q (D t))
    ((-(rate q):ℂ)*Complex.I*backward q (D t)) t := by
  apply ((component_x a s t).ofReal_comp.sub
    ((component_y a s t).ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [backward];push_cast
  linear_combination -(rate q:ℂ)*bend q (D t)*Complex.I_sq

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.component_x
#print axioms ClosedSimilarity.Limits.Selected.Response.component_y
#print axioms ClosedSimilarity.Limits.Selected.Response.size_d
#print axioms ClosedSimilarity.Limits.Selected.Response.forward_d
#print axioms ClosedSimilarity.Limits.Selected.Response.backward_d
