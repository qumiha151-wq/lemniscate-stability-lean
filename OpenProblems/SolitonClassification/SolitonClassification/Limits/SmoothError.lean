import SolitonClassification.Limits.SmoothInput

/-! # A continuously differentiable remainder after subtracting the fast primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def drift (q : Input) :=
  fderiv ℝ primitive q ((0:Data),inputField q)

def error (q : Input) : State :=
  gain q • inputField q - (2:ℝ) • drift q

theorem error_smooth {q : Input} (h : 0<W q.2) (s : inputSpeed q≠0) :
    ContDiffAt ℝ 1 error q := by
  have v := input_smooth h s
  exact ((gain_smooth h).smul v).sub (ContDiffAt.const_smul (2:ℝ)
    (((primitive_smooth h).fderiv_right (m:=1) (by norm_num)).clm_apply
      ((contDiffAt_const (c:=(0:Data))).prodMk v)))

theorem frozen_d {z : State} (h : 0<W z) (ε t : ℝ) :
    fderiv ℝ primitive (data ε t,z) (dataDot t,(0:State)) =
      field 0 (M t) (V t) z-mean z := by
  have v := ((primitive_smooth (q:=(data ε t,z)) h).differentiableAt
    (by norm_num)).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (l:=primitive) t v ((data_d ε t).prodMk
    (hasDerivAt_const t z))).unique (primitive_d ε t z)

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.error_smooth
#print axioms ClosedSimilarity.Limits.Phased.frozen_d
