import SolitonClassification.Limits.PhaseModes

/-! # An explicit antiderivative of the oscillating part at frozen load -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

abbrev Data := ℝ × ℝ × ℝ × ℝ
abbrev Input := Data × State
def data (ε t : ℝ) : Data := (ε,M t,V t,excess t)
def dataDot (t : ℝ) : Data := (0,V t,-2*M t^3,M t^2-γ)
def packed (r t : ℝ) (z : State) : Input := (data (eps r) (phase r t),z)
def primitive (q : Input) : State :=
  let m := q.1.2.1
  let v := q.1.2.2.1
  let z := q.2
  (√(W z))⁻¹ • modes z q.1.2.2.2 m (m^3/3) (-(m*v/3)) (m*v/3)

theorem data_d (ε t : ℝ) : HasDerivAt (data ε) (dataDot t) t :=
  (hasDerivAt_const _ _).prodMk ((M_d t).prodMk ((V_d t).prodMk (excess_d t)))

theorem primitive_d (ε t : ℝ) (z : State) :
    HasDerivAt (fun u => primitive (data ε u,z))
      (field 0 (M t) (V t) z-mean z) t := by
  have k : HasDerivAt (fun u => M u^3/3) (M t^2*V t) t := by
    apply (((M_d t).pow 3).div_const 3).congr_deriv
    norm_num;ring
  have i := ((M_d t).mul (V_d t)).div_const 3
  have a : HasDerivAt (fun u => -(M u*V u/3)) (M t^4-1/3) t := by
    apply i.neg.congr_deriv
    linear_combination -1/3*oval t
  have b : HasDerivAt (fun u => M u*V u/3) (V t^2-2/3) t := by
    apply i.congr_deriv
    linear_combination -2/3*oval t
  rw [←modes_diff]
  exact (modes_d (excess_d _) (M_d _) k a b z).const_smul ((√(W z))⁻¹)

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.primitive_d
